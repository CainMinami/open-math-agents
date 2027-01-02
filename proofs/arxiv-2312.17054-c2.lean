import OMAStatements.S_arxiv_2312_17054_c2

open OMA.S_arxiv_2312_17054_c2
namespace KroneckerBlockCertificate

/- Finite arithmetic blocks certify the signed character sum in the registered definition. -/
private def parts (i : Fin 3) : List ℕ :=
  if i.val = 0 then [4, 4, 4, 4, 2, 2] else if i.val = 1 then [4, 4, 3, 3, 3, 3] else [4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem sumConsEq {a b : ℤ} {as bs : List ℤ}
    (h : a = b) (hs : as.sum = bs.sum) : (a :: as).sum = (b :: bs).sum := by
  simp only [List.sum_cons, h, hs]

private theorem disproofOfValley
    (shift0 : shiftedCoefficient 4 3 parts 0 = 2)
    (shift1 : shiftedCoefficient 4 3 parts 1 = 1)
    (shift2 : shiftedCoefficient 4 3 parts 2 = 2)
    : ¬ (type_of% @OMA.S_arxiv_2312_17054_c2.main) := by
  intro h
  have hp : ∀ i : Fin 3, (parts i).sum = 20 ∧ (parts i).Pairwise (· ≥ ·) ∧
      ∀ r ∈ parts i, 0 < r ∧ r ≤ 4 := by
    intro i
    fin_cases i <;> refine ⟨by decide, by decide, ?_⟩ <;> simp [parts]
  have hu := h 3 4 20 parts (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) hp
  change UnimodalOn (shiftedCoefficient 4 3 parts) (-2) (2) at hu
  rcases hu with h | ⟨peak, _, _, rising, falling⟩
  · omega
  by_cases hp : peak ≤ 1
  · have hf := falling 1 hp (by omega)
    rw [show (1 : ℤ) + 1 = 2 by decide, shift2, shift1] at hf
    norm_num at hf
  · have hf := rising 0 (by omega) (by omega)
    rw [show (0 : ℤ) + 1 = 1 by decide, shift0, shift1] at hf
    norm_num at hf

private def beta0 : List (List ℕ) := [[9, 8, 5, 4], [9, 8, 7, 2], [17, 4, 3, 2]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p1 :
    classSum 2432902008176640000 beta0 19 19 1 [1] = 12449327445930375000 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p2 :
    classSum 2432902008176640000 beta0 19 18 2 [2] = -1080385457391840600 := by
  have coef0p2p1 : classSum 2432902008176640000 beta0 18 17 1 [2, 1] = -9953944249289040000 := by
    decide +kernel
  have coef0p2p2 : classSum 2432902008176640000 beta0 18 16 2 [2, 2] = 8873558791897199400 := by
    have coef0p2p2p1 : classSum 2432902008176640000 beta0 17 15 1 [2, 2, 1] = 5483221783664625000 := by
      decide +kernel
    have coef0p2p2p2 : classSum 2432902008176640000 beta0 17 14 2 [2, 2, 2] = 3390337008232574400 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 15 1 [2, 2, 1], classSum 2432902008176640000 beta0 17 14 2 [2, 2, 2]] : List ℤ).sum = 8873558791897199400
    refine (sumConsEq coef0p2p2p1 (sumConsEq coef0p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  change ([classSum 2432902008176640000 beta0 18 17 1 [2, 1], classSum 2432902008176640000 beta0 18 16 2 [2, 2]] : List ℤ).sum = -1080385457391840600
  refine (sumConsEq coef0p2p1 (sumConsEq coef0p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p3 :
    classSum 2432902008176640000 beta0 19 17 3 [3] = 11074699716554073600 := by
  have coef0p3p1 : classSum 2432902008176640000 beta0 18 16 1 [3, 1] = 9385620381397260000 := by
    decide +kernel
  have coef0p3p2 : classSum 2432902008176640000 beta0 18 15 2 [3, 2] = -268425700460517600 := by
    decide +kernel
  have coef0p3p3 : classSum 2432902008176640000 beta0 18 14 3 [3, 3] = 1957505035617331200 := by
    have coef0p3p3p1 : classSum 2432902008176640000 beta0 17 13 1 [3, 3, 1] = 2466843666256569600 := by
      decide +kernel
    have coef0p3p3p2 : classSum 2432902008176640000 beta0 17 12 2 [3, 3, 2] = -442911180526214400 := by
      decide +kernel
    have coef0p3p3p3 : classSum 2432902008176640000 beta0 17 11 3 [3, 3, 3] = -66427450113024000 := by
      have coef0p3p3p3p1 : classSum 2432902008176640000 beta0 16 10 1 [3, 3, 3, 1] = -112220912643840000 := by
        decide +kernel
      have coef0p3p3p3p2 : classSum 2432902008176640000 beta0 16 9 2 [3, 3, 3, 2] = -202359681748224000 := by
        decide +kernel
      have coef0p3p3p3p3 : classSum 2432902008176640000 beta0 16 8 3 [3, 3, 3, 3] = 248153144279040000 := by
        have coef0p3p3p3p3p1 : classSum 2432902008176640000 beta0 15 7 1 [3, 3, 3, 3, 1] = 235325343052800000 := by
          decide +kernel
        have coef0p3p3p3p3p2 : classSum 2432902008176640000 beta0 15 6 2 [3, 3, 3, 3, 2] = -68519230940160000 := by
          decide +kernel
        have coef0p3p3p3p3p3 : classSum 2432902008176640000 beta0 15 5 3 [3, 3, 3, 3, 3] = 81347032166400000 := by
          decide +kernel
        change ([classSum 2432902008176640000 beta0 15 7 1 [3, 3, 3, 3, 1], classSum 2432902008176640000 beta0 15 6 2 [3, 3, 3, 3, 2], classSum 2432902008176640000 beta0 15 5 3 [3, 3, 3, 3, 3]] : List ℤ).sum = 248153144279040000
        refine (sumConsEq coef0p3p3p3p3p1 (sumConsEq coef0p3p3p3p3p2 (sumConsEq coef0p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 2432902008176640000 beta0 16 10 1 [3, 3, 3, 1], classSum 2432902008176640000 beta0 16 9 2 [3, 3, 3, 2], classSum 2432902008176640000 beta0 16 8 3 [3, 3, 3, 3]] : List ℤ).sum = -66427450113024000
      refine (sumConsEq coef0p3p3p3p1 (sumConsEq coef0p3p3p3p2 (sumConsEq coef0p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 2432902008176640000 beta0 17 13 1 [3, 3, 1], classSum 2432902008176640000 beta0 17 12 2 [3, 3, 2], classSum 2432902008176640000 beta0 17 11 3 [3, 3, 3]] : List ℤ).sum = 1957505035617331200
    refine (sumConsEq coef0p3p3p1 (sumConsEq coef0p3p3p2 (sumConsEq coef0p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  change ([classSum 2432902008176640000 beta0 18 16 1 [3, 1], classSum 2432902008176640000 beta0 18 15 2 [3, 2], classSum 2432902008176640000 beta0 18 14 3 [3, 3]] : List ℤ).sum = 11074699716554073600
  refine (sumConsEq coef0p3p1 (sumConsEq coef0p3p2 (sumConsEq coef0p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p4 :
    classSum 2432902008176640000 beta0 19 16 4 [4] = -5433022568874700800 := by
  have coef0p4p1 : classSum 2432902008176640000 beta0 18 15 1 [4, 1] = -11907212688451080000 := by
    decide +kernel
  have coef0p4p2 : classSum 2432902008176640000 beta0 18 14 2 [4, 2] = 5390145713113761600 := by
    decide +kernel
  have coef0p4p3 : classSum 2432902008176640000 beta0 18 13 3 [4, 3] = 154931680224921600 := by
    have coef0p4p3p1 : classSum 2432902008176640000 beta0 17 12 1 [4, 3, 1] = -164518562054246400 := by
      decide +kernel
    have coef0p4p3p2 : classSum 2432902008176640000 beta0 17 11 2 [4, 3, 2] = -67765653488332800 := by
      decide +kernel
    have coef0p4p3p3 : classSum 2432902008176640000 beta0 17 10 3 [4, 3, 3] = 387215895767500800 := by
      have coef0p4p3p3p1 : classSum 2432902008176640000 beta0 16 9 1 [4, 3, 3, 1] = 328386236110732800 := by
        decide +kernel
      have coef0p4p3p3p2 : classSum 2432902008176640000 beta0 16 8 2 [4, 3, 3, 2] = 34318279195200000 := by
        decide +kernel
      have coef0p4p3p3p3 : classSum 2432902008176640000 beta0 16 7 3 [4, 3, 3, 3] = 24511380461568000 := by
        decide +kernel
      change ([classSum 2432902008176640000 beta0 16 9 1 [4, 3, 3, 1], classSum 2432902008176640000 beta0 16 8 2 [4, 3, 3, 2], classSum 2432902008176640000 beta0 16 7 3 [4, 3, 3, 3]] : List ℤ).sum = 387215895767500800
      refine (sumConsEq coef0p4p3p3p1 (sumConsEq coef0p4p3p3p2 (sumConsEq coef0p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 2432902008176640000 beta0 17 12 1 [4, 3, 1], classSum 2432902008176640000 beta0 17 11 2 [4, 3, 2], classSum 2432902008176640000 beta0 17 10 3 [4, 3, 3]] : List ℤ).sum = 154931680224921600
    refine (sumConsEq coef0p4p3p1 (sumConsEq coef0p4p3p2 (sumConsEq coef0p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef0p4p4 : classSum 2432902008176640000 beta0 18 12 4 [4, 4] = 929112726237696000 := by
    have coef0p4p4p1 : classSum 2432902008176640000 beta0 17 11 1 [4, 4, 1] = 492445307554200000 := by
      decide +kernel
    have coef0p4p4p2 : classSum 2432902008176640000 beta0 17 10 2 [4, 4, 2] = 383236497844200000 := by
      decide +kernel
    have coef0p4p4p3 : classSum 2432902008176640000 beta0 17 9 3 [4, 4, 3] = -60611360793984000 := by
      have coef0p4p4p3p1 : classSum 2432902008176640000 beta0 16 8 1 [4, 4, 3, 1] = -10295483758560000 := by
        decide +kernel
      have coef0p4p4p3p2 : classSum 2432902008176640000 beta0 16 7 2 [4, 4, 3, 2] = 30640063630176000 := by
        decide +kernel
      have coef0p4p4p3p3 : classSum 2432902008176640000 beta0 16 6 3 [4, 4, 3, 3] = -80955940665600000 := by
        decide +kernel
      change ([classSum 2432902008176640000 beta0 16 8 1 [4, 4, 3, 1], classSum 2432902008176640000 beta0 16 7 2 [4, 4, 3, 2], classSum 2432902008176640000 beta0 16 6 3 [4, 4, 3, 3]] : List ℤ).sum = -60611360793984000
      refine (sumConsEq coef0p4p4p3p1 (sumConsEq coef0p4p4p3p2 (sumConsEq coef0p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef0p4p4p4 : classSum 2432902008176640000 beta0 17 8 4 [4, 4, 4] = 114042281633280000 := by
      have coef0p4p4p4p1 : classSum 2432902008176640000 beta0 16 7 1 [4, 4, 4, 1] = 29619314813088000 := by
        decide +kernel
      have coef0p4p4p4p2 : classSum 2432902008176640000 beta0 16 6 2 [4, 4, 4, 2] = 7127642602080000 := by
        decide +kernel
      have coef0p4p4p4p3 : classSum 2432902008176640000 beta0 16 5 3 [4, 4, 4, 3] = -36746957415168000 := by
        decide +kernel
      have coef0p4p4p4p4 : classSum 2432902008176640000 beta0 16 4 4 [4, 4, 4, 4] = 114042281633280000 := by
        decide +kernel
      change ([classSum 2432902008176640000 beta0 16 7 1 [4, 4, 4, 1], classSum 2432902008176640000 beta0 16 6 2 [4, 4, 4, 2], classSum 2432902008176640000 beta0 16 5 3 [4, 4, 4, 3], classSum 2432902008176640000 beta0 16 4 4 [4, 4, 4, 4]] : List ℤ).sum = 114042281633280000
      refine (sumConsEq coef0p4p4p4p1 (sumConsEq coef0p4p4p4p2 (sumConsEq coef0p4p4p4p3 (sumConsEq coef0p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 2432902008176640000 beta0 17 11 1 [4, 4, 1], classSum 2432902008176640000 beta0 17 10 2 [4, 4, 2], classSum 2432902008176640000 beta0 17 9 3 [4, 4, 3], classSum 2432902008176640000 beta0 17 8 4 [4, 4, 4]] : List ℤ).sum = 929112726237696000
    refine (sumConsEq coef0p4p4p1 (sumConsEq coef0p4p4p2 (sumConsEq coef0p4p4p3 (sumConsEq coef0p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  change ([classSum 2432902008176640000 beta0 18 15 1 [4, 1], classSum 2432902008176640000 beta0 18 14 2 [4, 2], classSum 2432902008176640000 beta0 18 13 3 [4, 3], classSum 2432902008176640000 beta0 18 12 4 [4, 4]] : List ℤ).sum = -5433022568874700800
  refine (sumConsEq coef0p4p1 (sumConsEq coef0p4p2 (sumConsEq coef0p4p3 (sumConsEq coef0p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p5 :
    classSum 2432902008176640000 beta0 19 15 5 [5] = 569994184772812800 := by
  have coef0p5p1 : classSum 2432902008176640000 beta0 18 14 1 [5, 1] = -519313642848000000 := by
    decide +kernel
  have coef0p5p2 : classSum 2432902008176640000 beta0 18 13 2 [5, 2] = -1088494357299148800 := by
    decide +kernel
  have coef0p5p3 : classSum 2432902008176640000 beta0 18 12 3 [5, 3] = 1748279128000204800 := by
    have coef0p5p3p1 : classSum 2432902008176640000 beta0 17 11 1 [5, 3, 1] = 1959840522319680000 := by
      decide +kernel
    have coef0p5p3p2 : classSum 2432902008176640000 beta0 17 10 2 [5, 3, 2] = 98787366553075200 := by
      decide +kernel
    have coef0p5p3p3 : classSum 2432902008176640000 beta0 17 9 3 [5, 3, 3] = -310348760872550400 := by
      have coef0p5p3p3p1 : classSum 2432902008176640000 beta0 16 8 1 [5, 3, 3, 1] = 10742277863116800 := by
        decide +kernel
      have coef0p5p3p3p2 : classSum 2432902008176640000 beta0 16 7 2 [5, 3, 3, 2] = 6299478414028800 := by
        decide +kernel
      have coef0p5p3p3p3 : classSum 2432902008176640000 beta0 16 6 3 [5, 3, 3, 3] = -327390517149696000 := by
        decide +kernel
      change ([classSum 2432902008176640000 beta0 16 8 1 [5, 3, 3, 1], classSum 2432902008176640000 beta0 16 7 2 [5, 3, 3, 2], classSum 2432902008176640000 beta0 16 6 3 [5, 3, 3, 3]] : List ℤ).sum = -310348760872550400
      refine (sumConsEq coef0p5p3p3p1 (sumConsEq coef0p5p3p3p2 (sumConsEq coef0p5p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 2432902008176640000 beta0 17 11 1 [5, 3, 1], classSum 2432902008176640000 beta0 17 10 2 [5, 3, 2], classSum 2432902008176640000 beta0 17 9 3 [5, 3, 3]] : List ℤ).sum = 1748279128000204800
    refine (sumConsEq coef0p5p3p1 (sumConsEq coef0p5p3p2 (sumConsEq coef0p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef0p5p4 : classSum 2432902008176640000 beta0 18 11 4 [5, 4] = -321200991317606400 := by
    have coef0p5p4p1 : classSum 2432902008176640000 beta0 17 10 1 [5, 4, 1] = -336847109639040000 := by
      decide +kernel
    have coef0p5p4p2 : classSum 2432902008176640000 beta0 17 9 2 [5, 4, 2] = 19242372281932800 := by
      decide +kernel
    have coef0p5p4p3 : classSum 2432902008176640000 beta0 17 8 3 [5, 4, 3] = -7940721832243200 := by
      have coef0p5p4p3p1 : classSum 2432902008176640000 beta0 16 7 1 [5, 4, 3, 1] = -2660986571443200 := by
        decide +kernel
      have coef0p5p4p3p2 : classSum 2432902008176640000 beta0 16 6 2 [5, 4, 3, 2] = -49882938744038400 := by
        decide +kernel
      have coef0p5p4p3p3 : classSum 2432902008176640000 beta0 16 5 3 [5, 4, 3, 3] = 44603203483238400 := by
        decide +kernel
      change ([classSum 2432902008176640000 beta0 16 7 1 [5, 4, 3, 1], classSum 2432902008176640000 beta0 16 6 2 [5, 4, 3, 2], classSum 2432902008176640000 beta0 16 5 3 [5, 4, 3, 3]] : List ℤ).sum = -7940721832243200
      refine (sumConsEq coef0p5p4p3p1 (sumConsEq coef0p5p4p3p2 (sumConsEq coef0p5p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef0p5p4p4 : classSum 2432902008176640000 beta0 17 7 4 [5, 4, 4] = 4344467871744000 := by
      have coef0p5p4p4p1 : classSum 2432902008176640000 beta0 16 6 1 [5, 4, 4, 1] = 27152924198400000 := by
        decide +kernel
      have coef0p5p4p4p2 : classSum 2432902008176640000 beta0 16 5 2 [5, 4, 4, 2] = -25342729251840000 := by
        decide +kernel
      have coef0p5p4p4p3 : classSum 2432902008176640000 beta0 16 4 3 [5, 4, 4, 3] = 2534272925184000 := by
        decide +kernel
      have coef0p5p4p4p4 : classSum 2432902008176640000 beta0 16 3 4 [5, 4, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 2432902008176640000 beta0 16 6 1 [5, 4, 4, 1], classSum 2432902008176640000 beta0 16 5 2 [5, 4, 4, 2], classSum 2432902008176640000 beta0 16 4 3 [5, 4, 4, 3], classSum 2432902008176640000 beta0 16 3 4 [5, 4, 4, 4]] : List ℤ).sum = 4344467871744000
      refine (sumConsEq coef0p5p4p4p1 (sumConsEq coef0p5p4p4p2 (sumConsEq coef0p5p4p4p3 (sumConsEq coef0p5p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 2432902008176640000 beta0 17 10 1 [5, 4, 1], classSum 2432902008176640000 beta0 17 9 2 [5, 4, 2], classSum 2432902008176640000 beta0 17 8 3 [5, 4, 3], classSum 2432902008176640000 beta0 17 7 4 [5, 4, 4]] : List ℤ).sum = -321200991317606400
    refine (sumConsEq coef0p5p4p1 (sumConsEq coef0p5p4p2 (sumConsEq coef0p5p4p3 (sumConsEq coef0p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef0p5p5 : classSum 2432902008176640000 beta0 18 10 5 [5, 5] = 750724048237363200 := by
    have coef0p5p5p1 : classSum 2432902008176640000 beta0 17 9 1 [5, 5, 1] = 1086116967936000000 := by
      decide +kernel
    have coef0p5p5p2 : classSum 2432902008176640000 beta0 17 8 2 [5, 5, 2] = -353156966107545600 := by
      decide +kernel
    have coef0p5p5p3 : classSum 2432902008176640000 beta0 17 7 3 [5, 5, 3] = 66422086572441600 := by
      decide +kernel
    have coef0p5p5p4 : classSum 2432902008176640000 beta0 17 6 4 [5, 5, 4] = -48658040163532800 := by
      have coef0p5p5p4p1 : classSum 2432902008176640000 beta0 16 5 1 [5, 5, 4, 1] = -33790305669120000 := by
        decide +kernel
      have coef0p5p5p4p2 : classSum 2432902008176640000 beta0 16 4 2 [5, 5, 4, 2] = -4054836680294400 := by
        decide +kernel
      have coef0p5p5p4p3 : classSum 2432902008176640000 beta0 16 3 3 [5, 5, 4, 3] = -10812897814118400 := by
        decide +kernel
      have coef0p5p5p4p4 : classSum 2432902008176640000 beta0 16 2 4 [5, 5, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 2432902008176640000 beta0 16 5 1 [5, 5, 4, 1], classSum 2432902008176640000 beta0 16 4 2 [5, 5, 4, 2], classSum 2432902008176640000 beta0 16 3 3 [5, 5, 4, 3], classSum 2432902008176640000 beta0 16 2 4 [5, 5, 4, 4]] : List ℤ).sum = -48658040163532800
      refine (sumConsEq coef0p5p5p4p1 (sumConsEq coef0p5p5p4p2 (sumConsEq coef0p5p5p4p3 (sumConsEq coef0p5p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef0p5p5p5 : classSum 2432902008176640000 beta0 17 5 5 [5, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 9 1 [5, 5, 1], classSum 2432902008176640000 beta0 17 8 2 [5, 5, 2], classSum 2432902008176640000 beta0 17 7 3 [5, 5, 3], classSum 2432902008176640000 beta0 17 6 4 [5, 5, 4], classSum 2432902008176640000 beta0 17 5 5 [5, 5, 5]] : List ℤ).sum = 750724048237363200
    refine (sumConsEq coef0p5p5p1 (sumConsEq coef0p5p5p2 (sumConsEq coef0p5p5p3 (sumConsEq coef0p5p5p4 (sumConsEq coef0p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  change ([classSum 2432902008176640000 beta0 18 14 1 [5, 1], classSum 2432902008176640000 beta0 18 13 2 [5, 2], classSum 2432902008176640000 beta0 18 12 3 [5, 3], classSum 2432902008176640000 beta0 18 11 4 [5, 4], classSum 2432902008176640000 beta0 18 10 5 [5, 5]] : List ℤ).sum = 569994184772812800
  refine (sumConsEq coef0p5p1 (sumConsEq coef0p5p2 (sumConsEq coef0p5p3 (sumConsEq coef0p5p4 (sumConsEq coef0p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p6 :
    classSum 2432902008176640000 beta0 19 14 6 [6] = -8920640696647680000 := by
  have coef0p6p1 : classSum 2432902008176640000 beta0 18 13 1 [6, 1] = -10280332873819008000 := by
    decide +kernel
  have coef0p6p2 : classSum 2432902008176640000 beta0 18 12 2 [6, 2] = 1431027266917248000 := by
    decide +kernel
  have coef0p6p3 : classSum 2432902008176640000 beta0 18 11 3 [6, 3] = -66266543895552000 := by
    have coef0p6p3p1 : classSum 2432902008176640000 beta0 17 10 1 [6, 3, 1] = 119939941465344000 := by
      decide +kernel
    have coef0p6p3p2 : classSum 2432902008176640000 beta0 17 9 2 [6, 3, 2] = -194841785698560000 := by
      decide +kernel
    have coef0p6p3p3 : classSum 2432902008176640000 beta0 17 8 3 [6, 3, 3] = 8635300337664000 := by
      have coef0p6p3p3p1 : classSum 2432902008176640000 beta0 16 7 1 [6, 3, 3, 1] = 5162407810560000 := by
        decide +kernel
      have coef0p6p3p3p2 : classSum 2432902008176640000 beta0 16 6 2 [6, 3, 3, 2] = 469309800960000 := by
        decide +kernel
      have coef0p6p3p3p3 : classSum 2432902008176640000 beta0 16 5 3 [6, 3, 3, 3] = 3003582726144000 := by
        decide +kernel
      change ([classSum 2432902008176640000 beta0 16 7 1 [6, 3, 3, 1], classSum 2432902008176640000 beta0 16 6 2 [6, 3, 3, 2], classSum 2432902008176640000 beta0 16 5 3 [6, 3, 3, 3]] : List ℤ).sum = 8635300337664000
      refine (sumConsEq coef0p6p3p3p1 (sumConsEq coef0p6p3p3p2 (sumConsEq coef0p6p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 2432902008176640000 beta0 17 10 1 [6, 3, 1], classSum 2432902008176640000 beta0 17 9 2 [6, 3, 2], classSum 2432902008176640000 beta0 17 8 3 [6, 3, 3]] : List ℤ).sum = -66266543895552000
    refine (sumConsEq coef0p6p3p1 (sumConsEq coef0p6p3p2 (sumConsEq coef0p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef0p6p4 : classSum 2432902008176640000 beta0 18 10 4 [6, 4] = -5068545850368000 := by
    have coef0p6p4p1 : classSum 2432902008176640000 beta0 17 9 1 [6, 4, 1] = 31162170783744000 := by
      decide +kernel
    have coef0p6p4p2 : classSum 2432902008176640000 beta0 17 8 2 [6, 4, 2] = -48432771459072000 := by
      decide +kernel
    have coef0p6p4p3 : classSum 2432902008176640000 beta0 17 7 3 [6, 4, 3] = 54439936911360000 := by
      decide +kernel
    have coef0p6p4p4 : classSum 2432902008176640000 beta0 17 6 4 [6, 4, 4] = -42237882086400000 := by
      have coef0p6p4p4p1 : classSum 2432902008176640000 beta0 16 5 1 [6, 4, 4, 1] = -40829952683520000 := by
        decide +kernel
      have coef0p6p4p4p2 : classSum 2432902008176640000 beta0 16 4 2 [6, 4, 4, 2] = -4223788208640000 := by
        decide +kernel
      have coef0p6p4p4p3 : classSum 2432902008176640000 beta0 16 3 3 [6, 4, 4, 3] = 2815858805760000 := by
        decide +kernel
      have coef0p6p4p4p4 : classSum 2432902008176640000 beta0 16 2 4 [6, 4, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 2432902008176640000 beta0 16 5 1 [6, 4, 4, 1], classSum 2432902008176640000 beta0 16 4 2 [6, 4, 4, 2], classSum 2432902008176640000 beta0 16 3 3 [6, 4, 4, 3], classSum 2432902008176640000 beta0 16 2 4 [6, 4, 4, 4]] : List ℤ).sum = -42237882086400000
      refine (sumConsEq coef0p6p4p4p1 (sumConsEq coef0p6p4p4p2 (sumConsEq coef0p6p4p4p3 (sumConsEq coef0p6p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 2432902008176640000 beta0 17 9 1 [6, 4, 1], classSum 2432902008176640000 beta0 17 8 2 [6, 4, 2], classSum 2432902008176640000 beta0 17 7 3 [6, 4, 3], classSum 2432902008176640000 beta0 17 6 4 [6, 4, 4]] : List ℤ).sum = -5068545850368000
    refine (sumConsEq coef0p6p4p1 (sumConsEq coef0p6p4p2 (sumConsEq coef0p6p4p3 (sumConsEq coef0p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef0p6p5 : classSum 2432902008176640000 beta0 18 9 5 [6, 5] = 0 := by
    have coef0p6p5p1 : classSum 2432902008176640000 beta0 17 8 1 [6, 5, 1] = 37450922116608000 := by
      decide +kernel
    have coef0p6p5p2 : classSum 2432902008176640000 beta0 17 7 2 [6, 5, 2] = -26187486893568000 := by
      decide +kernel
    have coef0p6p5p3 : classSum 2432902008176640000 beta0 17 6 3 [6, 5, 3] = 9010748178432000 := by
      decide +kernel
    have coef0p6p5p4 : classSum 2432902008176640000 beta0 17 5 4 [6, 5, 4] = -20274183401472000 := by
      decide +kernel
    have coef0p6p5p5 : classSum 2432902008176640000 beta0 17 4 5 [6, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 8 1 [6, 5, 1], classSum 2432902008176640000 beta0 17 7 2 [6, 5, 2], classSum 2432902008176640000 beta0 17 6 3 [6, 5, 3], classSum 2432902008176640000 beta0 17 5 4 [6, 5, 4], classSum 2432902008176640000 beta0 17 4 5 [6, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef0p6p5p1 (sumConsEq coef0p6p5p2 (sumConsEq coef0p6p5p3 (sumConsEq coef0p6p5p4 (sumConsEq coef0p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef0p6p6 : classSum 2432902008176640000 beta0 18 8 6 [6, 6] = 0 := by
    have coef0p6p6p1 : classSum 2432902008176640000 beta0 17 7 1 [6, 6, 1] = 22996180247040000 := by
      decide +kernel
    have coef0p6p6p2 : classSum 2432902008176640000 beta0 17 6 2 [6, 6, 2] = 16425843033600000 := by
      decide +kernel
    have coef0p6p6p3 : classSum 2432902008176640000 beta0 17 5 3 [6, 6, 3] = 11263435223040000 := by
      decide +kernel
    have coef0p6p6p4 : classSum 2432902008176640000 beta0 17 4 4 [6, 6, 4] = -50685458503680000 := by
      decide +kernel
    have coef0p6p6p5 : classSum 2432902008176640000 beta0 17 3 5 [6, 6, 5] = 0 := by
      decide +kernel
    have coef0p6p6p6 : classSum 2432902008176640000 beta0 17 2 6 [6, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 7 1 [6, 6, 1], classSum 2432902008176640000 beta0 17 6 2 [6, 6, 2], classSum 2432902008176640000 beta0 17 5 3 [6, 6, 3], classSum 2432902008176640000 beta0 17 4 4 [6, 6, 4], classSum 2432902008176640000 beta0 17 3 5 [6, 6, 5], classSum 2432902008176640000 beta0 17 2 6 [6, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef0p6p6p1 (sumConsEq coef0p6p6p2 (sumConsEq coef0p6p6p3 (sumConsEq coef0p6p6p4 (sumConsEq coef0p6p6p5 (sumConsEq coef0p6p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  change ([classSum 2432902008176640000 beta0 18 13 1 [6, 1], classSum 2432902008176640000 beta0 18 12 2 [6, 2], classSum 2432902008176640000 beta0 18 11 3 [6, 3], classSum 2432902008176640000 beta0 18 10 4 [6, 4], classSum 2432902008176640000 beta0 18 9 5 [6, 5], classSum 2432902008176640000 beta0 18 8 6 [6, 6]] : List ℤ).sum = -8920640696647680000
  refine (sumConsEq coef0p6p1 (sumConsEq coef0p6p2 (sumConsEq coef0p6p3 (sumConsEq coef0p6p4 (sumConsEq coef0p6p5 (sumConsEq coef0p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p7 :
    classSum 2432902008176640000 beta0 19 13 7 [7] = -2780459437916160000 := by
  have coef0p7p1 : classSum 2432902008176640000 beta0 18 12 1 [7, 1] = -141668761768934400 := by
    decide +kernel
  have coef0p7p2 : classSum 2432902008176640000 beta0 18 11 2 [7, 2] = -2290110478579123200 := by
    decide +kernel
  have coef0p7p3 : classSum 2432902008176640000 beta0 18 10 3 [7, 3] = -242675181497548800 := by
    have coef0p7p3p1 : classSum 2432902008176640000 beta0 17 9 1 [7, 3, 1] = 70233776079667200 := by
      decide +kernel
    have coef0p7p3p2 : classSum 2432902008176640000 beta0 17 8 2 [7, 3, 2] = -389714858717184000 := by
      decide +kernel
    have coef0p7p3p3 : classSum 2432902008176640000 beta0 17 7 3 [7, 3, 3] = 76805901139968000 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 9 1 [7, 3, 1], classSum 2432902008176640000 beta0 17 8 2 [7, 3, 2], classSum 2432902008176640000 beta0 17 7 3 [7, 3, 3]] : List ℤ).sum = -242675181497548800
    refine (sumConsEq coef0p7p3p1 (sumConsEq coef0p7p3p2 (sumConsEq coef0p7p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef0p7p4 : classSum 2432902008176640000 beta0 18 9 4 [7, 4] = -217223393587200000 := by
    have coef0p7p4p1 : classSum 2432902008176640000 beta0 17 8 1 [7, 4, 1] = -207166754995200000 := by
      decide +kernel
    have coef0p7p4p2 : classSum 2432902008176640000 beta0 17 7 2 [7, 4, 2] = -6516701807616000 := by
      decide +kernel
    have coef0p7p4p3 : classSum 2432902008176640000 beta0 17 6 3 [7, 4, 3] = 22526870446080000 := by
      decide +kernel
    have coef0p7p4p4 : classSum 2432902008176640000 beta0 17 5 4 [7, 4, 4] = -26066807230464000 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 8 1 [7, 4, 1], classSum 2432902008176640000 beta0 17 7 2 [7, 4, 2], classSum 2432902008176640000 beta0 17 6 3 [7, 4, 3], classSum 2432902008176640000 beta0 17 5 4 [7, 4, 4]] : List ℤ).sum = -217223393587200000
    refine (sumConsEq coef0p7p4p1 (sumConsEq coef0p7p4p2 (sumConsEq coef0p7p4p3 (sumConsEq coef0p7p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef0p7p5 : classSum 2432902008176640000 beta0 18 8 5 [7, 5] = 111218377516646400 := by
    have coef0p7p5p1 : classSum 2432902008176640000 beta0 17 7 1 [7, 5, 1] = 65794552324300800 := by
      decide +kernel
    have coef0p7p5p2 : classSum 2432902008176640000 beta0 17 6 2 [7, 5, 2] = -15012550090137600 := by
      decide +kernel
    have coef0p7p5p3 : classSum 2432902008176640000 beta0 17 5 3 [7, 5, 3] = -10812897814118400 := by
      decide +kernel
    have coef0p7p5p4 : classSum 2432902008176640000 beta0 17 4 4 [7, 5, 4] = 43444678717440000 := by
      decide +kernel
    have coef0p7p5p5 : classSum 2432902008176640000 beta0 17 3 5 [7, 5, 5] = 27804594379161600 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 7 1 [7, 5, 1], classSum 2432902008176640000 beta0 17 6 2 [7, 5, 2], classSum 2432902008176640000 beta0 17 5 3 [7, 5, 3], classSum 2432902008176640000 beta0 17 4 4 [7, 5, 4], classSum 2432902008176640000 beta0 17 3 5 [7, 5, 5]] : List ℤ).sum = 111218377516646400
    refine (sumConsEq coef0p7p5p1 (sumConsEq coef0p7p5p2 (sumConsEq coef0p7p5p3 (sumConsEq coef0p7p5p4 (sumConsEq coef0p7p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef0p7p6 : classSum 2432902008176640000 beta0 18 7 6 [7, 6] = 0 := by
    have coef0p7p6p1 : classSum 2432902008176640000 beta0 17 6 1 [7, 6, 1] = 0 := by
      decide +kernel
    have coef0p7p6p2 : classSum 2432902008176640000 beta0 17 5 2 [7, 6, 2] = 0 := by
      decide +kernel
    have coef0p7p6p3 : classSum 2432902008176640000 beta0 17 4 3 [7, 6, 3] = 0 := by
      decide +kernel
    have coef0p7p6p4 : classSum 2432902008176640000 beta0 17 3 4 [7, 6, 4] = 0 := by
      decide +kernel
    have coef0p7p6p5 : classSum 2432902008176640000 beta0 17 2 5 [7, 6, 5] = 0 := by
      decide +kernel
    have coef0p7p6p6 : classSum 2432902008176640000 beta0 17 1 6 [7, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 6 1 [7, 6, 1], classSum 2432902008176640000 beta0 17 5 2 [7, 6, 2], classSum 2432902008176640000 beta0 17 4 3 [7, 6, 3], classSum 2432902008176640000 beta0 17 3 4 [7, 6, 4], classSum 2432902008176640000 beta0 17 2 5 [7, 6, 5], classSum 2432902008176640000 beta0 17 1 6 [7, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef0p7p6p1 (sumConsEq coef0p7p6p2 (sumConsEq coef0p7p6p3 (sumConsEq coef0p7p6p4 (sumConsEq coef0p7p6p5 (sumConsEq coef0p7p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef0p7p7 : classSum 2432902008176640000 beta0 18 6 7 [7, 7] = 0 := by
    have coef0p7p7p1 : classSum 2432902008176640000 beta0 17 5 1 [7, 7, 1] = 0 := by
      decide +kernel
    have coef0p7p7p2 : classSum 2432902008176640000 beta0 17 4 2 [7, 7, 2] = 0 := by
      decide +kernel
    have coef0p7p7p3 : classSum 2432902008176640000 beta0 17 3 3 [7, 7, 3] = 0 := by
      decide +kernel
    have coef0p7p7p4 : classSum 2432902008176640000 beta0 17 2 4 [7, 7, 4] = 0 := by
      decide +kernel
    have coef0p7p7p5 : classSum 2432902008176640000 beta0 17 1 5 [7, 7, 5] = 0 := by
      decide +kernel
    have coef0p7p7p6 : classSum 2432902008176640000 beta0 17 0 6 [7, 7, 6] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 5 1 [7, 7, 1], classSum 2432902008176640000 beta0 17 4 2 [7, 7, 2], classSum 2432902008176640000 beta0 17 3 3 [7, 7, 3], classSum 2432902008176640000 beta0 17 2 4 [7, 7, 4], classSum 2432902008176640000 beta0 17 1 5 [7, 7, 5], classSum 2432902008176640000 beta0 17 0 6 [7, 7, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef0p7p7p1 (sumConsEq coef0p7p7p2 (sumConsEq coef0p7p7p3 (sumConsEq coef0p7p7p4 (sumConsEq coef0p7p7p5 (sumConsEq coef0p7p7p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  change ([classSum 2432902008176640000 beta0 18 12 1 [7, 1], classSum 2432902008176640000 beta0 18 11 2 [7, 2], classSum 2432902008176640000 beta0 18 10 3 [7, 3], classSum 2432902008176640000 beta0 18 9 4 [7, 4], classSum 2432902008176640000 beta0 18 8 5 [7, 5], classSum 2432902008176640000 beta0 18 7 6 [7, 6], classSum 2432902008176640000 beta0 18 6 7 [7, 7]] : List ℤ).sum = -2780459437916160000
  refine (sumConsEq coef0p7p1 (sumConsEq coef0p7p2 (sumConsEq coef0p7p3 (sumConsEq coef0p7p4 (sumConsEq coef0p7p5 (sumConsEq coef0p7p6 (sumConsEq coef0p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p8 :
    classSum 2432902008176640000 beta0 19 12 8 [8] = -1824676506132480000 := by
  have coef0p8p1 : classSum 2432902008176640000 beta0 18 11 1 [8, 1] = -1011509280381600000 := by
    decide +kernel
  have coef0p8p2 : classSum 2432902008176640000 beta0 18 10 2 [8, 2] = -832878237391200000 := by
    decide +kernel
  have coef0p8p3 : classSum 2432902008176640000 beta0 18 9 3 [8, 3] = -56317176115200000 := by
    have coef0p8p3p1 : classSum 2432902008176640000 beta0 17 8 1 [8, 3, 1] = -81659905367040000 := by
      decide +kernel
    have coef0p8p3p2 : classSum 2432902008176640000 beta0 17 7 2 [8, 3, 2] = -33790305669120000 := by
      decide +kernel
    have coef0p8p3p3 : classSum 2432902008176640000 beta0 17 6 3 [8, 3, 3] = 59133034920960000 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 8 1 [8, 3, 1], classSum 2432902008176640000 beta0 17 7 2 [8, 3, 2], classSum 2432902008176640000 beta0 17 6 3 [8, 3, 3]] : List ℤ).sum = -56317176115200000
    refine (sumConsEq coef0p8p3p1 (sumConsEq coef0p8p3p2 (sumConsEq coef0p8p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef0p8p4 : classSum 2432902008176640000 beta0 18 8 4 [8, 4] = 76028187755520000 := by
    have coef0p8p4p1 : classSum 2432902008176640000 beta0 17 7 1 [8, 4, 1] = 3167841156480000 := by
      decide +kernel
    have coef0p8p4p2 : classSum 2432902008176640000 beta0 17 6 2 [8, 4, 2] = 47517617347200000 := by
      decide +kernel
    have coef0p8p4p3 : classSum 2432902008176640000 beta0 17 5 3 [8, 4, 3] = -50685458503680000 := by
      decide +kernel
    have coef0p8p4p4 : classSum 2432902008176640000 beta0 17 4 4 [8, 4, 4] = 76028187755520000 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 7 1 [8, 4, 1], classSum 2432902008176640000 beta0 17 6 2 [8, 4, 2], classSum 2432902008176640000 beta0 17 5 3 [8, 4, 3], classSum 2432902008176640000 beta0 17 4 4 [8, 4, 4]] : List ℤ).sum = 76028187755520000
    refine (sumConsEq coef0p8p4p1 (sumConsEq coef0p8p4p2 (sumConsEq coef0p8p4p3 (sumConsEq coef0p8p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef0p8p5 : classSum 2432902008176640000 beta0 18 7 5 [8, 5] = 0 := by
    have coef0p8p5p1 : classSum 2432902008176640000 beta0 17 6 1 [8, 5, 1] = 0 := by
      decide +kernel
    have coef0p8p5p2 : classSum 2432902008176640000 beta0 17 5 2 [8, 5, 2] = 0 := by
      decide +kernel
    have coef0p8p5p3 : classSum 2432902008176640000 beta0 17 4 3 [8, 5, 3] = 0 := by
      decide +kernel
    have coef0p8p5p4 : classSum 2432902008176640000 beta0 17 3 4 [8, 5, 4] = 0 := by
      decide +kernel
    have coef0p8p5p5 : classSum 2432902008176640000 beta0 17 2 5 [8, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 6 1 [8, 5, 1], classSum 2432902008176640000 beta0 17 5 2 [8, 5, 2], classSum 2432902008176640000 beta0 17 4 3 [8, 5, 3], classSum 2432902008176640000 beta0 17 3 4 [8, 5, 4], classSum 2432902008176640000 beta0 17 2 5 [8, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef0p8p5p1 (sumConsEq coef0p8p5p2 (sumConsEq coef0p8p5p3 (sumConsEq coef0p8p5p4 (sumConsEq coef0p8p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef0p8p6 : classSum 2432902008176640000 beta0 18 6 6 [8, 6] = 0 := by
    have coef0p8p6p1 : classSum 2432902008176640000 beta0 17 5 1 [8, 6, 1] = 0 := by
      decide +kernel
    have coef0p8p6p2 : classSum 2432902008176640000 beta0 17 4 2 [8, 6, 2] = 0 := by
      decide +kernel
    have coef0p8p6p3 : classSum 2432902008176640000 beta0 17 3 3 [8, 6, 3] = 0 := by
      decide +kernel
    have coef0p8p6p4 : classSum 2432902008176640000 beta0 17 2 4 [8, 6, 4] = 0 := by
      decide +kernel
    have coef0p8p6p5 : classSum 2432902008176640000 beta0 17 1 5 [8, 6, 5] = 0 := by
      decide +kernel
    have coef0p8p6p6 : classSum 2432902008176640000 beta0 17 0 6 [8, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 5 1 [8, 6, 1], classSum 2432902008176640000 beta0 17 4 2 [8, 6, 2], classSum 2432902008176640000 beta0 17 3 3 [8, 6, 3], classSum 2432902008176640000 beta0 17 2 4 [8, 6, 4], classSum 2432902008176640000 beta0 17 1 5 [8, 6, 5], classSum 2432902008176640000 beta0 17 0 6 [8, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef0p8p6p1 (sumConsEq coef0p8p6p2 (sumConsEq coef0p8p6p3 (sumConsEq coef0p8p6p4 (sumConsEq coef0p8p6p5 (sumConsEq coef0p8p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef0p8p7 : classSum 2432902008176640000 beta0 18 5 7 [8, 7] = 0 := by
    decide +kernel
  have coef0p8p8 : classSum 2432902008176640000 beta0 18 4 8 [8, 8] = 0 := by
    decide +kernel
  change ([classSum 2432902008176640000 beta0 18 11 1 [8, 1], classSum 2432902008176640000 beta0 18 10 2 [8, 2], classSum 2432902008176640000 beta0 18 9 3 [8, 3], classSum 2432902008176640000 beta0 18 8 4 [8, 4], classSum 2432902008176640000 beta0 18 7 5 [8, 5], classSum 2432902008176640000 beta0 18 6 6 [8, 6], classSum 2432902008176640000 beta0 18 5 7 [8, 7], classSum 2432902008176640000 beta0 18 4 8 [8, 8]] : List ℤ).sum = -1824676506132480000
  refine (sumConsEq coef0p8p1 (sumConsEq coef0p8p2 (sumConsEq coef0p8p3 (sumConsEq coef0p8p4 (sumConsEq coef0p8p5 (sumConsEq coef0p8p6 (sumConsEq coef0p8p7 (sumConsEq coef0p8p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p9 :
    classSum 2432902008176640000 beta0 19 11 9 [9] = 810967336058880000 := by
  have coef0p9p1 : classSum 2432902008176640000 beta0 18 10 1 [9, 1] = 1216853269632000000 := by
    decide +kernel
  have coef0p9p2 : classSum 2432902008176640000 beta0 18 9 2 [9, 2] = -302905954391040000 := by
    decide +kernel
  have coef0p9p3 : classSum 2432902008176640000 beta0 18 8 3 [9, 3] = -35399367843840000 := by
    have coef0p9p3p1 : classSum 2432902008176640000 beta0 17 7 1 [9, 3, 1] = -7240779786240000 := by
      decide +kernel
    have coef0p9p3p2 : classSum 2432902008176640000 beta0 17 6 2 [9, 3, 2] = -28158588057600000 := by
      decide +kernel
    have coef0p9p3p3 : classSum 2432902008176640000 beta0 17 5 3 [9, 3, 3] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 7 1 [9, 3, 1], classSum 2432902008176640000 beta0 17 6 2 [9, 3, 2], classSum 2432902008176640000 beta0 17 5 3 [9, 3, 3]] : List ℤ).sum = -35399367843840000
    refine (sumConsEq coef0p9p3p1 (sumConsEq coef0p9p3p2 (sumConsEq coef0p9p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef0p9p4 : classSum 2432902008176640000 beta0 18 7 4 [9, 4] = -67580611338240000 := by
    have coef0p9p4p1 : classSum 2432902008176640000 beta0 17 6 1 [9, 4, 1] = -56317176115200000 := by
      decide +kernel
    have coef0p9p4p2 : classSum 2432902008176640000 beta0 17 5 2 [9, 4, 2] = -33790305669120000 := by
      decide +kernel
    have coef0p9p4p3 : classSum 2432902008176640000 beta0 17 4 3 [9, 4, 3] = 22526870446080000 := by
      decide +kernel
    have coef0p9p4p4 : classSum 2432902008176640000 beta0 17 3 4 [9, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 6 1 [9, 4, 1], classSum 2432902008176640000 beta0 17 5 2 [9, 4, 2], classSum 2432902008176640000 beta0 17 4 3 [9, 4, 3], classSum 2432902008176640000 beta0 17 3 4 [9, 4, 4]] : List ℤ).sum = -67580611338240000
    refine (sumConsEq coef0p9p4p1 (sumConsEq coef0p9p4p2 (sumConsEq coef0p9p4p3 (sumConsEq coef0p9p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef0p9p5 : classSum 2432902008176640000 beta0 18 6 5 [9, 5] = 0 := by
    have coef0p9p5p1 : classSum 2432902008176640000 beta0 17 5 1 [9, 5, 1] = 0 := by
      decide +kernel
    have coef0p9p5p2 : classSum 2432902008176640000 beta0 17 4 2 [9, 5, 2] = 0 := by
      decide +kernel
    have coef0p9p5p3 : classSum 2432902008176640000 beta0 17 3 3 [9, 5, 3] = 0 := by
      decide +kernel
    have coef0p9p5p4 : classSum 2432902008176640000 beta0 17 2 4 [9, 5, 4] = 0 := by
      decide +kernel
    have coef0p9p5p5 : classSum 2432902008176640000 beta0 17 1 5 [9, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 5 1 [9, 5, 1], classSum 2432902008176640000 beta0 17 4 2 [9, 5, 2], classSum 2432902008176640000 beta0 17 3 3 [9, 5, 3], classSum 2432902008176640000 beta0 17 2 4 [9, 5, 4], classSum 2432902008176640000 beta0 17 1 5 [9, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef0p9p5p1 (sumConsEq coef0p9p5p2 (sumConsEq coef0p9p5p3 (sumConsEq coef0p9p5p4 (sumConsEq coef0p9p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef0p9p6 : classSum 2432902008176640000 beta0 18 5 6 [9, 6] = 0 := by
    decide +kernel
  have coef0p9p7 : classSum 2432902008176640000 beta0 18 4 7 [9, 7] = 0 := by
    decide +kernel
  have coef0p9p8 : classSum 2432902008176640000 beta0 18 3 8 [9, 8] = 0 := by
    decide +kernel
  have coef0p9p9 : classSum 2432902008176640000 beta0 18 2 9 [9, 9] = 0 := by
    decide +kernel
  change ([classSum 2432902008176640000 beta0 18 10 1 [9, 1], classSum 2432902008176640000 beta0 18 9 2 [9, 2], classSum 2432902008176640000 beta0 18 8 3 [9, 3], classSum 2432902008176640000 beta0 18 7 4 [9, 4], classSum 2432902008176640000 beta0 18 6 5 [9, 5], classSum 2432902008176640000 beta0 18 5 6 [9, 6], classSum 2432902008176640000 beta0 18 4 7 [9, 7], classSum 2432902008176640000 beta0 18 3 8 [9, 8], classSum 2432902008176640000 beta0 18 2 9 [9, 9]] : List ℤ).sum = 810967336058880000
  refine (sumConsEq coef0p9p1 (sumConsEq coef0p9p2 (sumConsEq coef0p9p3 (sumConsEq coef0p9p4 (sumConsEq coef0p9p5 (sumConsEq coef0p9p6 (sumConsEq coef0p9p7 (sumConsEq coef0p9p8 (sumConsEq coef0p9p9 (show ([] : List ℤ).sum = [].sum from rfl)))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p10 :
    classSum 2432902008176640000 beta0 19 10 10 [10] = 0 := by
  have coef0p10p1 : classSum 2432902008176640000 beta0 18 9 1 [10, 1] = 0 := by
    decide +kernel
  have coef0p10p2 : classSum 2432902008176640000 beta0 18 8 2 [10, 2] = 0 := by
    decide +kernel
  have coef0p10p3 : classSum 2432902008176640000 beta0 18 7 3 [10, 3] = 0 := by
    decide +kernel
  have coef0p10p4 : classSum 2432902008176640000 beta0 18 6 4 [10, 4] = 0 := by
    have coef0p10p4p1 : classSum 2432902008176640000 beta0 17 5 1 [10, 4, 1] = 0 := by
      decide +kernel
    have coef0p10p4p2 : classSum 2432902008176640000 beta0 17 4 2 [10, 4, 2] = 0 := by
      decide +kernel
    have coef0p10p4p3 : classSum 2432902008176640000 beta0 17 3 3 [10, 4, 3] = 0 := by
      decide +kernel
    have coef0p10p4p4 : classSum 2432902008176640000 beta0 17 2 4 [10, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 2432902008176640000 beta0 17 5 1 [10, 4, 1], classSum 2432902008176640000 beta0 17 4 2 [10, 4, 2], classSum 2432902008176640000 beta0 17 3 3 [10, 4, 3], classSum 2432902008176640000 beta0 17 2 4 [10, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef0p10p4p1 (sumConsEq coef0p10p4p2 (sumConsEq coef0p10p4p3 (sumConsEq coef0p10p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef0p10p5 : classSum 2432902008176640000 beta0 18 5 5 [10, 5] = 0 := by
    decide +kernel
  have coef0p10p6 : classSum 2432902008176640000 beta0 18 4 6 [10, 6] = 0 := by
    decide +kernel
  have coef0p10p7 : classSum 2432902008176640000 beta0 18 3 7 [10, 7] = 0 := by
    decide +kernel
  have coef0p10p8 : classSum 2432902008176640000 beta0 18 2 8 [10, 8] = 0 := by
    decide +kernel
  have coef0p10p9 : classSum 2432902008176640000 beta0 18 1 9 [10, 9] = 0 := by
    decide +kernel
  have coef0p10p10 : classSum 2432902008176640000 beta0 18 0 10 [10, 10] = 0 := by
    decide +kernel
  change ([classSum 2432902008176640000 beta0 18 9 1 [10, 1], classSum 2432902008176640000 beta0 18 8 2 [10, 2], classSum 2432902008176640000 beta0 18 7 3 [10, 3], classSum 2432902008176640000 beta0 18 6 4 [10, 4], classSum 2432902008176640000 beta0 18 5 5 [10, 5], classSum 2432902008176640000 beta0 18 4 6 [10, 6], classSum 2432902008176640000 beta0 18 3 7 [10, 7], classSum 2432902008176640000 beta0 18 2 8 [10, 8], classSum 2432902008176640000 beta0 18 1 9 [10, 9], classSum 2432902008176640000 beta0 18 0 10 [10, 10]] : List ℤ).sum = 0
  refine (sumConsEq coef0p10p1 (sumConsEq coef0p10p2 (sumConsEq coef0p10p3 (sumConsEq coef0p10p4 (sumConsEq coef0p10p5 (sumConsEq coef0p10p6 (sumConsEq coef0p10p7 (sumConsEq coef0p10p8 (sumConsEq coef0p10p9 (sumConsEq coef0p10p10 (show ([] : List ℤ).sum = [].sum from rfl))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p11 :
    classSum 2432902008176640000 beta0 19 9 11 [11] = 0 := by
  have coef0p11p1 : classSum 2432902008176640000 beta0 18 8 1 [11, 1] = 0 := by
    decide +kernel
  have coef0p11p2 : classSum 2432902008176640000 beta0 18 7 2 [11, 2] = 0 := by
    decide +kernel
  have coef0p11p3 : classSum 2432902008176640000 beta0 18 6 3 [11, 3] = 0 := by
    decide +kernel
  have coef0p11p4 : classSum 2432902008176640000 beta0 18 5 4 [11, 4] = 0 := by
    decide +kernel
  have coef0p11p5 : classSum 2432902008176640000 beta0 18 4 5 [11, 5] = 0 := by
    decide +kernel
  have coef0p11p6 : classSum 2432902008176640000 beta0 18 3 6 [11, 6] = 0 := by
    decide +kernel
  have coef0p11p7 : classSum 2432902008176640000 beta0 18 2 7 [11, 7] = 0 := by
    decide +kernel
  have coef0p11p8 : classSum 2432902008176640000 beta0 18 1 8 [11, 8] = 0 := by
    decide +kernel
  have coef0p11p9 : classSum 2432902008176640000 beta0 18 0 9 [11, 9] = 0 := by
    decide +kernel
  change ([classSum 2432902008176640000 beta0 18 8 1 [11, 1], classSum 2432902008176640000 beta0 18 7 2 [11, 2], classSum 2432902008176640000 beta0 18 6 3 [11, 3], classSum 2432902008176640000 beta0 18 5 4 [11, 4], classSum 2432902008176640000 beta0 18 4 5 [11, 5], classSum 2432902008176640000 beta0 18 3 6 [11, 6], classSum 2432902008176640000 beta0 18 2 7 [11, 7], classSum 2432902008176640000 beta0 18 1 8 [11, 8], classSum 2432902008176640000 beta0 18 0 9 [11, 9]] : List ℤ).sum = 0
  refine (sumConsEq coef0p11p1 (sumConsEq coef0p11p2 (sumConsEq coef0p11p3 (sumConsEq coef0p11p4 (sumConsEq coef0p11p5 (sumConsEq coef0p11p6 (sumConsEq coef0p11p7 (sumConsEq coef0p11p8 (sumConsEq coef0p11p9 (show ([] : List ℤ).sum = [].sum from rfl)))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p12 :
    classSum 2432902008176640000 beta0 19 8 12 [12] = 0 := by
  have coef0p12p1 : classSum 2432902008176640000 beta0 18 7 1 [12, 1] = 0 := by
    decide +kernel
  have coef0p12p2 : classSum 2432902008176640000 beta0 18 6 2 [12, 2] = 0 := by
    decide +kernel
  have coef0p12p3 : classSum 2432902008176640000 beta0 18 5 3 [12, 3] = 0 := by
    decide +kernel
  have coef0p12p4 : classSum 2432902008176640000 beta0 18 4 4 [12, 4] = 0 := by
    decide +kernel
  have coef0p12p5 : classSum 2432902008176640000 beta0 18 3 5 [12, 5] = 0 := by
    decide +kernel
  have coef0p12p6 : classSum 2432902008176640000 beta0 18 2 6 [12, 6] = 0 := by
    decide +kernel
  have coef0p12p7 : classSum 2432902008176640000 beta0 18 1 7 [12, 7] = 0 := by
    decide +kernel
  have coef0p12p8 : classSum 2432902008176640000 beta0 18 0 8 [12, 8] = 0 := by
    decide +kernel
  change ([classSum 2432902008176640000 beta0 18 7 1 [12, 1], classSum 2432902008176640000 beta0 18 6 2 [12, 2], classSum 2432902008176640000 beta0 18 5 3 [12, 3], classSum 2432902008176640000 beta0 18 4 4 [12, 4], classSum 2432902008176640000 beta0 18 3 5 [12, 5], classSum 2432902008176640000 beta0 18 2 6 [12, 6], classSum 2432902008176640000 beta0 18 1 7 [12, 7], classSum 2432902008176640000 beta0 18 0 8 [12, 8]] : List ℤ).sum = 0
  refine (sumConsEq coef0p12p1 (sumConsEq coef0p12p2 (sumConsEq coef0p12p3 (sumConsEq coef0p12p4 (sumConsEq coef0p12p5 (sumConsEq coef0p12p6 (sumConsEq coef0p12p7 (sumConsEq coef0p12p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p13 :
    classSum 2432902008176640000 beta0 19 7 13 [13] = 0 := by
  have coef0p13p1 : classSum 2432902008176640000 beta0 18 6 1 [13, 1] = 0 := by
    decide +kernel
  have coef0p13p2 : classSum 2432902008176640000 beta0 18 5 2 [13, 2] = 0 := by
    decide +kernel
  have coef0p13p3 : classSum 2432902008176640000 beta0 18 4 3 [13, 3] = 0 := by
    decide +kernel
  have coef0p13p4 : classSum 2432902008176640000 beta0 18 3 4 [13, 4] = 0 := by
    decide +kernel
  have coef0p13p5 : classSum 2432902008176640000 beta0 18 2 5 [13, 5] = 0 := by
    decide +kernel
  have coef0p13p6 : classSum 2432902008176640000 beta0 18 1 6 [13, 6] = 0 := by
    decide +kernel
  have coef0p13p7 : classSum 2432902008176640000 beta0 18 0 7 [13, 7] = 0 := by
    decide +kernel
  change ([classSum 2432902008176640000 beta0 18 6 1 [13, 1], classSum 2432902008176640000 beta0 18 5 2 [13, 2], classSum 2432902008176640000 beta0 18 4 3 [13, 3], classSum 2432902008176640000 beta0 18 3 4 [13, 4], classSum 2432902008176640000 beta0 18 2 5 [13, 5], classSum 2432902008176640000 beta0 18 1 6 [13, 6], classSum 2432902008176640000 beta0 18 0 7 [13, 7]] : List ℤ).sum = 0
  refine (sumConsEq coef0p13p1 (sumConsEq coef0p13p2 (sumConsEq coef0p13p3 (sumConsEq coef0p13p4 (sumConsEq coef0p13p5 (sumConsEq coef0p13p6 (sumConsEq coef0p13p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p14 :
    classSum 2432902008176640000 beta0 19 6 14 [14] = 0 := by
  have coef0p14p1 : classSum 2432902008176640000 beta0 18 5 1 [14, 1] = 0 := by
    decide +kernel
  have coef0p14p2 : classSum 2432902008176640000 beta0 18 4 2 [14, 2] = 0 := by
    decide +kernel
  have coef0p14p3 : classSum 2432902008176640000 beta0 18 3 3 [14, 3] = 0 := by
    decide +kernel
  have coef0p14p4 : classSum 2432902008176640000 beta0 18 2 4 [14, 4] = 0 := by
    decide +kernel
  have coef0p14p5 : classSum 2432902008176640000 beta0 18 1 5 [14, 5] = 0 := by
    decide +kernel
  have coef0p14p6 : classSum 2432902008176640000 beta0 18 0 6 [14, 6] = 0 := by
    decide +kernel
  change ([classSum 2432902008176640000 beta0 18 5 1 [14, 1], classSum 2432902008176640000 beta0 18 4 2 [14, 2], classSum 2432902008176640000 beta0 18 3 3 [14, 3], classSum 2432902008176640000 beta0 18 2 4 [14, 4], classSum 2432902008176640000 beta0 18 1 5 [14, 5], classSum 2432902008176640000 beta0 18 0 6 [14, 6]] : List ℤ).sum = 0
  refine (sumConsEq coef0p14p1 (sumConsEq coef0p14p2 (sumConsEq coef0p14p3 (sumConsEq coef0p14p4 (sumConsEq coef0p14p5 (sumConsEq coef0p14p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p15 :
    classSum 2432902008176640000 beta0 19 5 15 [15] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p16 :
    classSum 2432902008176640000 beta0 19 4 16 [16] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p17 :
    classSum 2432902008176640000 beta0 19 3 17 [17] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p18 :
    classSum 2432902008176640000 beta0 19 2 18 [18] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p19 :
    classSum 2432902008176640000 beta0 19 1 19 [19] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0p20 :
    classSum 2432902008176640000 beta0 19 0 20 [20] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef0 :
    classSum 2432902008176640000 beta0 20 20 20 [] = 4865804016353280000 := by
  change ([classSum 2432902008176640000 beta0 19 19 1 [1], classSum 2432902008176640000 beta0 19 18 2 [2], classSum 2432902008176640000 beta0 19 17 3 [3], classSum 2432902008176640000 beta0 19 16 4 [4], classSum 2432902008176640000 beta0 19 15 5 [5], classSum 2432902008176640000 beta0 19 14 6 [6], classSum 2432902008176640000 beta0 19 13 7 [7], classSum 2432902008176640000 beta0 19 12 8 [8], classSum 2432902008176640000 beta0 19 11 9 [9], classSum 2432902008176640000 beta0 19 10 10 [10], classSum 2432902008176640000 beta0 19 9 11 [11], classSum 2432902008176640000 beta0 19 8 12 [12], classSum 2432902008176640000 beta0 19 7 13 [13], classSum 2432902008176640000 beta0 19 6 14 [14], classSum 2432902008176640000 beta0 19 5 15 [15], classSum 2432902008176640000 beta0 19 4 16 [16], classSum 2432902008176640000 beta0 19 3 17 [17], classSum 2432902008176640000 beta0 19 2 18 [18], classSum 2432902008176640000 beta0 19 1 19 [19], classSum 2432902008176640000 beta0 19 0 20 [20]] : List ℤ).sum = 4865804016353280000
  refine (sumConsEq coef0p1 (sumConsEq coef0p2 (sumConsEq coef0p3 (sumConsEq coef0p4 (sumConsEq coef0p5 (sumConsEq coef0p6 (sumConsEq coef0p7 (sumConsEq coef0p8 (sumConsEq coef0p9 (sumConsEq coef0p10 (sumConsEq coef0p11 (sumConsEq coef0p12 (sumConsEq coef0p13 (sumConsEq coef0p14 (sumConsEq coef0p15 (sumConsEq coef0p16 (sumConsEq coef0p17 (sumConsEq coef0p18 (sumConsEq coef0p19 (sumConsEq coef0p20 (show ([] : List ℤ).sum = [].sum from rfl))))))))))))))))))))).trans ?_
  decide

private theorem shift0 : shiftedCoefficient 4 3 parts 0 = 2 := by
  change (↑(classSum 2432902008176640000 beta0 20 20 20 []) : ℚ) / 2432902008176640000 = 2
  rw [coef0]
  norm_num

private def beta1 : List (List ℕ) := [[10, 9, 6, 5], [10, 9, 8, 3], [18, 5, 4, 3]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p1 :
    classSum 620448401733239439360000 beta1 23 23 1 [1] = 32782930959750145092318400 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p2 :
    classSum 620448401733239439360000 beta1 23 22 2 [2] = -21622830305520438177543360 := by
  have coef1p2p1 : classSum 620448401733239439360000 beta1 22 21 1 [2, 1] = -44619490153157097290112000 := by
    decide +kernel
  have coef1p2p2 : classSum 620448401733239439360000 beta1 22 20 2 [2, 2] = 22996659847636659112568640 := by
    have coef1p2p2p1 : classSum 620448401733239439360000 beta1 21 19 1 [2, 2, 1] = 31673516475307797810720000 := by
      decide +kernel
    have coef1p2p2p2 : classSum 620448401733239439360000 beta1 21 18 2 [2, 2, 2] = -8676856627671138698151360 := by
      have coef1p2p2p2p1 : classSum 620448401733239439360000 beta1 20 17 1 [2, 2, 2, 1] = -11671008523834184423458560 := by
        decide +kernel
      have coef1p2p2p2p2 : classSum 620448401733239439360000 beta1 20 16 2 [2, 2, 2, 2] = 2994151896163045725307200 := by
        have coef1p2p2p2p2p1 : classSum 620448401733239439360000 beta1 19 15 1 [2, 2, 2, 2, 1] = 2298833813031491548612800 := by
          decide +kernel
        have coef1p2p2p2p2p2 : classSum 620448401733239439360000 beta1 19 14 2 [2, 2, 2, 2, 2] = 695318083131554176694400 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 15 1 [2, 2, 2, 2, 1], classSum 620448401733239439360000 beta1 19 14 2 [2, 2, 2, 2, 2]] : List ℤ).sum = 2994151896163045725307200
        refine (sumConsEq coef1p2p2p2p2p1 (sumConsEq coef1p2p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 17 1 [2, 2, 2, 1], classSum 620448401733239439360000 beta1 20 16 2 [2, 2, 2, 2]] : List ℤ).sum = -8676856627671138698151360
      refine (sumConsEq coef1p2p2p2p1 (sumConsEq coef1p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 19 1 [2, 2, 1], classSum 620448401733239439360000 beta1 21 18 2 [2, 2, 2]] : List ℤ).sum = 22996659847636659112568640
    refine (sumConsEq coef1p2p2p1 (sumConsEq coef1p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  change ([classSum 620448401733239439360000 beta1 22 21 1 [2, 1], classSum 620448401733239439360000 beta1 22 20 2 [2, 2]] : List ℤ).sum = -21622830305520438177543360
  refine (sumConsEq coef1p2p1 (sumConsEq coef1p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p3 :
    classSum 620448401733239439360000 beta1 23 21 3 [3] = 12060384365268597822464000 := by
  have coef1p3p1 : classSum 620448401733239439360000 beta1 22 20 1 [3, 1] = 12650383457104916242720000 := by
    decide +kernel
  have coef1p3p2 : classSum 620448401733239439360000 beta1 22 19 2 [3, 2] = -2420996059343270905816320 := by
    have coef1p3p2p1 : classSum 620448401733239439360000 beta1 21 18 1 [3, 2, 1] = -2573992952788720186563840 := by
      decide +kernel
    have coef1p3p2p2 : classSum 620448401733239439360000 beta1 21 17 2 [3, 2, 2] = 152996893445449280747520 := by
      have coef1p3p2p2p1 : classSum 620448401733239439360000 beta1 20 16 1 [3, 2, 2, 1] = 83428231110119191296000 := by
        decide +kernel
      have coef1p3p2p2p2 : classSum 620448401733239439360000 beta1 20 15 2 [3, 2, 2, 2] = 69568662335330089451520 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 16 1 [3, 2, 2, 1], classSum 620448401733239439360000 beta1 20 15 2 [3, 2, 2, 2]] : List ℤ).sum = 152996893445449280747520
      refine (sumConsEq coef1p3p2p2p1 (sumConsEq coef1p3p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 18 1 [3, 2, 1], classSum 620448401733239439360000 beta1 21 17 2 [3, 2, 2]] : List ℤ).sum = -2420996059343270905816320
    refine (sumConsEq coef1p3p2p1 (sumConsEq coef1p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef1p3p3 : classSum 620448401733239439360000 beta1 22 18 3 [3, 3] = 1830996967506952485560320 := by
    have coef1p3p3p1 : classSum 620448401733239439360000 beta1 21 17 1 [3, 3, 1] = 3043838754885263138003200 := by
      decide +kernel
    have coef1p3p3p2 : classSum 620448401733239439360000 beta1 21 16 2 [3, 3, 2] = -790828612582241025112320 := by
      have coef1p3p3p2p1 : classSum 620448401733239439360000 beta1 20 15 1 [3, 3, 2, 1] = -663636335406034107237120 := by
        decide +kernel
      have coef1p3p3p2p2 : classSum 620448401733239439360000 beta1 20 14 2 [3, 3, 2, 2] = -127192277176206917875200 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 15 1 [3, 3, 2, 1], classSum 620448401733239439360000 beta1 20 14 2 [3, 3, 2, 2]] : List ℤ).sum = -790828612582241025112320
      refine (sumConsEq coef1p3p3p2p1 (sumConsEq coef1p3p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef1p3p3p3 : classSum 620448401733239439360000 beta1 21 15 3 [3, 3, 3] = -422013174796069627330560 := by
      have coef1p3p3p3p1 : classSum 620448401733239439360000 beta1 20 14 1 [3, 3, 3, 1] = -2656509792203162255360 := by
        decide +kernel
      have coef1p3p3p3p2 : classSum 620448401733239439360000 beta1 20 13 2 [3, 3, 3, 2] = -175790226698245929369600 := by
        decide +kernel
      have coef1p3p3p3p3 : classSum 620448401733239439360000 beta1 20 12 3 [3, 3, 3, 3] = -243566438305620535705600 := by
        have coef1p3p3p3p3p1 : classSum 620448401733239439360000 beta1 19 11 1 [3, 3, 3, 3, 1] = 446428976955195563929600 := by
          decide +kernel
        have coef1p3p3p3p3p2 : classSum 620448401733239439360000 beta1 19 10 2 [3, 3, 3, 3, 2] = -49512737217415907635200 := by
          decide +kernel
        have coef1p3p3p3p3p3 : classSum 620448401733239439360000 beta1 19 9 3 [3, 3, 3, 3, 3] = -640482678043400192000000 := by
          have coef1p3p3p3p3p3p1 : classSum 620448401733239439360000 beta1 18 8 1 [3, 3, 3, 3, 3, 1] = 10208135007252582400000 := by
            decide +kernel
          have coef1p3p3p3p3p3p2 : classSum 620448401733239439360000 beta1 18 7 2 [3, 3, 3, 3, 3, 2] = -6774249193225113600000 := by
            decide +kernel
          have coef1p3p3p3p3p3p3 : classSum 620448401733239439360000 beta1 18 6 3 [3, 3, 3, 3, 3, 3] = -643916563857427660800000 := by
            decide +kernel
          change ([classSum 620448401733239439360000 beta1 18 8 1 [3, 3, 3, 3, 3, 1], classSum 620448401733239439360000 beta1 18 7 2 [3, 3, 3, 3, 3, 2], classSum 620448401733239439360000 beta1 18 6 3 [3, 3, 3, 3, 3, 3]] : List ℤ).sum = -640482678043400192000000
          refine (sumConsEq coef1p3p3p3p3p3p1 (sumConsEq coef1p3p3p3p3p3p2 (sumConsEq coef1p3p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 620448401733239439360000 beta1 19 11 1 [3, 3, 3, 3, 1], classSum 620448401733239439360000 beta1 19 10 2 [3, 3, 3, 3, 2], classSum 620448401733239439360000 beta1 19 9 3 [3, 3, 3, 3, 3]] : List ℤ).sum = -243566438305620535705600
        refine (sumConsEq coef1p3p3p3p3p1 (sumConsEq coef1p3p3p3p3p2 (sumConsEq coef1p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 14 1 [3, 3, 3, 1], classSum 620448401733239439360000 beta1 20 13 2 [3, 3, 3, 2], classSum 620448401733239439360000 beta1 20 12 3 [3, 3, 3, 3]] : List ℤ).sum = -422013174796069627330560
      refine (sumConsEq coef1p3p3p3p1 (sumConsEq coef1p3p3p3p2 (sumConsEq coef1p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 17 1 [3, 3, 1], classSum 620448401733239439360000 beta1 21 16 2 [3, 3, 2], classSum 620448401733239439360000 beta1 21 15 3 [3, 3, 3]] : List ℤ).sum = 1830996967506952485560320
    refine (sumConsEq coef1p3p3p1 (sumConsEq coef1p3p3p2 (sumConsEq coef1p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  change ([classSum 620448401733239439360000 beta1 22 20 1 [3, 1], classSum 620448401733239439360000 beta1 22 19 2 [3, 2], classSum 620448401733239439360000 beta1 22 18 3 [3, 3]] : List ℤ).sum = 12060384365268597822464000
  refine (sumConsEq coef1p3p1 (sumConsEq coef1p3p2 (sumConsEq coef1p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p4 :
    classSum 620448401733239439360000 beta1 23 20 4 [4] = -13022300207147494085222400 := by
  have coef1p4p1 : classSum 620448401733239439360000 beta1 22 19 1 [4, 1] = -34806062060777799792000000 := by
    decide +kernel
  have coef1p4p2 : classSum 620448401733239439360000 beta1 22 18 2 [4, 2] = 20813407333055357718297600 := by
    have coef1p4p2p1 : classSum 620448401733239439360000 beta1 21 17 1 [4, 2, 1] = 26136467954600683680000000 := by
      decide +kernel
    have coef1p4p2p2 : classSum 620448401733239439360000 beta1 21 16 2 [4, 2, 2] = -5323060621545325961702400 := by
      have coef1p4p2p2p1 : classSum 620448401733239439360000 beta1 20 15 1 [4, 2, 2, 1] = -4878300083420260328832000 := by
        decide +kernel
      have coef1p4p2p2p2 : classSum 620448401733239439360000 beta1 20 14 2 [4, 2, 2, 2] = -444760538125065632870400 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 15 1 [4, 2, 2, 1], classSum 620448401733239439360000 beta1 20 14 2 [4, 2, 2, 2]] : List ℤ).sum = -5323060621545325961702400
      refine (sumConsEq coef1p4p2p2p1 (sumConsEq coef1p4p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 17 1 [4, 2, 1], classSum 620448401733239439360000 beta1 21 16 2 [4, 2, 2]] : List ℤ).sum = 20813407333055357718297600
    refine (sumConsEq coef1p4p2p1 (sumConsEq coef1p4p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef1p4p3 : classSum 620448401733239439360000 beta1 22 17 3 [4, 3] = -747392733908645400576000 := by
    have coef1p4p3p1 : classSum 620448401733239439360000 beta1 21 16 1 [4, 3, 1] = -834282311101191912960000 := by
      decide +kernel
    have coef1p4p3p2 : classSum 620448401733239439360000 beta1 21 15 2 [4, 3, 2] = 316471621180369374720000 := by
      decide +kernel
    have coef1p4p3p3 : classSum 620448401733239439360000 beta1 21 14 3 [4, 3, 3] = -229582043987822862336000 := by
      have coef1p4p3p3p1 : classSum 620448401733239439360000 beta1 20 13 1 [4, 3, 3, 1] = -48430901178168142233600 := by
        decide +kernel
      have coef1p4p3p3p2 : classSum 620448401733239439360000 beta1 20 12 2 [4, 3, 3, 2] = 183246242831698894848000 := by
        decide +kernel
      have coef1p4p3p3p3 : classSum 620448401733239439360000 beta1 20 11 3 [4, 3, 3, 3] = -364397385641353614950400 := by
        have coef1p4p3p3p3p1 : classSum 620448401733239439360000 beta1 19 10 1 [4, 3, 3, 3, 1] = -332547416898476658278400 := by
          decide +kernel
        have coef1p4p3p3p3p2 : classSum 620448401733239439360000 beta1 19 9 2 [4, 3, 3, 3, 2] = -41250834510410004480000 := by
          decide +kernel
        have coef1p4p3p3p3p3 : classSum 620448401733239439360000 beta1 19 8 3 [4, 3, 3, 3, 3] = 9400865767533047808000 := by
          have coef1p4p3p3p3p3p1 : classSum 620448401733239439360000 beta1 18 7 1 [4, 3, 3, 3, 3, 1] = -2119173224482169856000 := by
            decide +kernel
          have coef1p4p3p3p3p3p2 : classSum 620448401733239439360000 beta1 18 6 2 [4, 3, 3, 3, 3, 2] = 5757415233347441664000 := by
            decide +kernel
          have coef1p4p3p3p3p3p3 : classSum 620448401733239439360000 beta1 18 5 3 [4, 3, 3, 3, 3, 3] = 5762623758667776000000 := by
            decide +kernel
          change ([classSum 620448401733239439360000 beta1 18 7 1 [4, 3, 3, 3, 3, 1], classSum 620448401733239439360000 beta1 18 6 2 [4, 3, 3, 3, 3, 2], classSum 620448401733239439360000 beta1 18 5 3 [4, 3, 3, 3, 3, 3]] : List ℤ).sum = 9400865767533047808000
          refine (sumConsEq coef1p4p3p3p3p3p1 (sumConsEq coef1p4p3p3p3p3p2 (sumConsEq coef1p4p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 620448401733239439360000 beta1 19 10 1 [4, 3, 3, 3, 1], classSum 620448401733239439360000 beta1 19 9 2 [4, 3, 3, 3, 2], classSum 620448401733239439360000 beta1 19 8 3 [4, 3, 3, 3, 3]] : List ℤ).sum = -364397385641353614950400
        refine (sumConsEq coef1p4p3p3p3p1 (sumConsEq coef1p4p3p3p3p2 (sumConsEq coef1p4p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 13 1 [4, 3, 3, 1], classSum 620448401733239439360000 beta1 20 12 2 [4, 3, 3, 2], classSum 620448401733239439360000 beta1 20 11 3 [4, 3, 3, 3]] : List ℤ).sum = -229582043987822862336000
      refine (sumConsEq coef1p4p3p3p1 (sumConsEq coef1p4p3p3p2 (sumConsEq coef1p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 16 1 [4, 3, 1], classSum 620448401733239439360000 beta1 21 15 2 [4, 3, 2], classSum 620448401733239439360000 beta1 21 14 3 [4, 3, 3]] : List ℤ).sum = -747392733908645400576000
    refine (sumConsEq coef1p4p3p1 (sumConsEq coef1p4p3p2 (sumConsEq coef1p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p4p4 : classSum 620448401733239439360000 beta1 22 16 4 [4, 4] = 1717747254483593389056000 := by
    have coef1p4p4p1 : classSum 620448401733239439360000 beta1 21 15 1 [4, 4, 1] = 1466882630843599569600000 := by
      decide +kernel
    have coef1p4p4p2 : classSum 620448401733239439360000 beta1 21 14 2 [4, 4, 2] = 183103225869026746483200 := by
      decide +kernel
    have coef1p4p4p3 : classSum 620448401733239439360000 beta1 21 13 3 [4, 4, 3] = 14891715324167038156800 := by
      have coef1p4p4p3p1 : classSum 620448401733239439360000 beta1 20 12 1 [4, 4, 3, 1] = 14616679065469863782400 := by
        decide +kernel
      have coef1p4p4p3p2 : classSum 620448401733239439360000 beta1 20 11 2 [4, 4, 3, 2] = 23275827080311373568000 := by
        decide +kernel
      have coef1p4p4p3p3 : classSum 620448401733239439360000 beta1 20 10 3 [4, 4, 3, 3] = -23000790821614199193600 := by
        have coef1p4p4p3p3p1 : classSum 620448401733239439360000 beta1 19 9 1 [4, 4, 3, 3, 1] = 7231742151973513574400 := by
          decide +kernel
        have coef1p4p4p3p3p2 : classSum 620448401733239439360000 beta1 19 8 2 [4, 4, 3, 3, 2] = 3009763770877543680000 := by
          decide +kernel
        have coef1p4p4p3p3p3 : classSum 620448401733239439360000 beta1 19 7 3 [4, 4, 3, 3, 3] = -33242296744465256448000 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 9 1 [4, 4, 3, 3, 1], classSum 620448401733239439360000 beta1 19 8 2 [4, 4, 3, 3, 2], classSum 620448401733239439360000 beta1 19 7 3 [4, 4, 3, 3, 3]] : List ℤ).sum = -23000790821614199193600
        refine (sumConsEq coef1p4p4p3p3p1 (sumConsEq coef1p4p4p3p3p2 (sumConsEq coef1p4p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 12 1 [4, 4, 3, 1], classSum 620448401733239439360000 beta1 20 11 2 [4, 4, 3, 2], classSum 620448401733239439360000 beta1 20 10 3 [4, 4, 3, 3]] : List ℤ).sum = 14891715324167038156800
      refine (sumConsEq coef1p4p4p3p1 (sumConsEq coef1p4p4p3p2 (sumConsEq coef1p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p4p4p4 : classSum 620448401733239439360000 beta1 21 12 4 [4, 4, 4] = 52869682446800034816000 := by
      have coef1p4p4p4p1 : classSum 620448401733239439360000 beta1 20 11 1 [4, 4, 4, 1] = 10706274194094775296000 := by
        decide +kernel
      have coef1p4p4p4p2 : classSum 620448401733239439360000 beta1 20 10 2 [4, 4, 4, 2] = -19323613107056434176000 := by
        decide +kernel
      have coef1p4p4p4p3 : classSum 620448401733239439360000 beta1 20 9 3 [4, 4, 4, 3] = 15680479200549875712000 := by
        have coef1p4p4p4p3p1 : classSum 620448401733239439360000 beta1 19 8 1 [4, 4, 4, 3, 1] = 7193939181802813440000 := by
          decide +kernel
        have coef1p4p4p4p3p2 : classSum 620448401733239439360000 beta1 19 7 2 [4, 4, 4, 3, 2] = -2285133622455011328000 := by
          decide +kernel
        have coef1p4p4p4p3p3 : classSum 620448401733239439360000 beta1 19 6 3 [4, 4, 4, 3, 3] = 10771673641202073600000 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 8 1 [4, 4, 4, 3, 1], classSum 620448401733239439360000 beta1 19 7 2 [4, 4, 4, 3, 2], classSum 620448401733239439360000 beta1 19 6 3 [4, 4, 4, 3, 3]] : List ℤ).sum = 15680479200549875712000
        refine (sumConsEq coef1p4p4p4p3p1 (sumConsEq coef1p4p4p4p3p2 (sumConsEq coef1p4p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef1p4p4p4p4 : classSum 620448401733239439360000 beta1 20 8 4 [4, 4, 4, 4] = 45806542159211817984000 := by
        have coef1p4p4p4p4p1 : classSum 620448401733239439360000 beta1 19 7 1 [4, 4, 4, 4, 1] = 45028961968237543296000 := by
          decide +kernel
        have coef1p4p4p4p4p2 : classSum 620448401733239439360000 beta1 19 6 2 [4, 4, 4, 4, 2] = 12330200171163498624000 := by
          decide +kernel
        have coef1p4p4p4p4p3 : classSum 620448401733239439360000 beta1 19 5 3 [4, 4, 4, 4, 3] = -11552619980189223936000 := by
          decide +kernel
        have coef1p4p4p4p4p4 : classSum 620448401733239439360000 beta1 19 4 4 [4, 4, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 7 1 [4, 4, 4, 4, 1], classSum 620448401733239439360000 beta1 19 6 2 [4, 4, 4, 4, 2], classSum 620448401733239439360000 beta1 19 5 3 [4, 4, 4, 4, 3], classSum 620448401733239439360000 beta1 19 4 4 [4, 4, 4, 4, 4]] : List ℤ).sum = 45806542159211817984000
        refine (sumConsEq coef1p4p4p4p4p1 (sumConsEq coef1p4p4p4p4p2 (sumConsEq coef1p4p4p4p4p3 (sumConsEq coef1p4p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 11 1 [4, 4, 4, 1], classSum 620448401733239439360000 beta1 20 10 2 [4, 4, 4, 2], classSum 620448401733239439360000 beta1 20 9 3 [4, 4, 4, 3], classSum 620448401733239439360000 beta1 20 8 4 [4, 4, 4, 4]] : List ℤ).sum = 52869682446800034816000
      refine (sumConsEq coef1p4p4p4p1 (sumConsEq coef1p4p4p4p2 (sumConsEq coef1p4p4p4p3 (sumConsEq coef1p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 15 1 [4, 4, 1], classSum 620448401733239439360000 beta1 21 14 2 [4, 4, 2], classSum 620448401733239439360000 beta1 21 13 3 [4, 4, 3], classSum 620448401733239439360000 beta1 21 12 4 [4, 4, 4]] : List ℤ).sum = 1717747254483593389056000
    refine (sumConsEq coef1p4p4p1 (sumConsEq coef1p4p4p2 (sumConsEq coef1p4p4p3 (sumConsEq coef1p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  change ([classSum 620448401733239439360000 beta1 22 19 1 [4, 1], classSum 620448401733239439360000 beta1 22 18 2 [4, 2], classSum 620448401733239439360000 beta1 22 17 3 [4, 3], classSum 620448401733239439360000 beta1 22 16 4 [4, 4]] : List ℤ).sum = -13022300207147494085222400
  refine (sumConsEq coef1p4p1 (sumConsEq coef1p4p2 (sumConsEq coef1p4p3 (sumConsEq coef1p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p5 :
    classSum 620448401733239439360000 beta1 23 19 5 [5] = -426799561681165041008640 := by
  have coef1p5p1 : classSum 620448401733239439360000 beta1 22 18 1 [5, 1] = -640055260166303107526400 := by
    decide +kernel
  have coef1p5p2 : classSum 620448401733239439360000 beta1 22 17 2 [5, 2] = -4796742849969504314200320 := by
    have coef1p5p2p1 : classSum 620448401733239439360000 beta1 21 16 1 [5, 2, 1] = -6674899522819189517856000 := by
      decide +kernel
    have coef1p5p2p2 : classSum 620448401733239439360000 beta1 21 15 2 [5, 2, 2] = 1878156672849685203655680 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 16 1 [5, 2, 1], classSum 620448401733239439360000 beta1 21 15 2 [5, 2, 2]] : List ℤ).sum = -4796742849969504314200320
    refine (sumConsEq coef1p5p2p1 (sumConsEq coef1p5p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef1p5p3 : classSum 620448401733239439360000 beta1 22 16 3 [5, 3] = 3009874793206924958515200 := by
    have coef1p5p3p1 : classSum 620448401733239439360000 beta1 21 15 1 [5, 3, 1] = 2760824034749783882880000 := by
      decide +kernel
    have coef1p5p3p2 : classSum 620448401733239439360000 beta1 21 14 2 [5, 3, 2] = 19416822992254447119360 := by
      decide +kernel
    have coef1p5p3p3 : classSum 620448401733239439360000 beta1 21 13 3 [5, 3, 3] = 229633935464886628515840 := by
      have coef1p5p3p3p1 : classSum 620448401733239439360000 beta1 20 12 1 [5, 3, 3, 1] = 258094087853708884377600 := by
        decide +kernel
      have coef1p5p3p3p2 : classSum 620448401733239439360000 beta1 20 11 2 [5, 3, 3, 2] = 185571566638710786293760 := by
        decide +kernel
      have coef1p5p3p3p3 : classSum 620448401733239439360000 beta1 20 10 3 [5, 3, 3, 3] = -214031719027533042155520 := by
        have coef1p5p3p3p3p1 : classSum 620448401733239439360000 beta1 19 9 1 [5, 3, 3, 3, 1] = -101590492360691739525120 := by
          decide +kernel
        have coef1p5p3p3p3p2 : classSum 620448401733239439360000 beta1 19 8 2 [5, 3, 3, 3, 2] = 13173129940385621606400 := by
          decide +kernel
        have coef1p5p3p3p3p3 : classSum 620448401733239439360000 beta1 19 7 3 [5, 3, 3, 3, 3] = -125614356607226924236800 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 9 1 [5, 3, 3, 3, 1], classSum 620448401733239439360000 beta1 19 8 2 [5, 3, 3, 3, 2], classSum 620448401733239439360000 beta1 19 7 3 [5, 3, 3, 3, 3]] : List ℤ).sum = -214031719027533042155520
        refine (sumConsEq coef1p5p3p3p3p1 (sumConsEq coef1p5p3p3p3p2 (sumConsEq coef1p5p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 12 1 [5, 3, 3, 1], classSum 620448401733239439360000 beta1 20 11 2 [5, 3, 3, 2], classSum 620448401733239439360000 beta1 20 10 3 [5, 3, 3, 3]] : List ℤ).sum = 229633935464886628515840
      refine (sumConsEq coef1p5p3p3p1 (sumConsEq coef1p5p3p3p2 (sumConsEq coef1p5p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 15 1 [5, 3, 1], classSum 620448401733239439360000 beta1 21 14 2 [5, 3, 2], classSum 620448401733239439360000 beta1 21 13 3 [5, 3, 3]] : List ℤ).sum = 3009874793206924958515200
    refine (sumConsEq coef1p5p3p1 (sumConsEq coef1p5p3p2 (sumConsEq coef1p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p5p4 : classSum 620448401733239439360000 beta1 22 15 4 [5, 4] = 115496962402008976588800 := by
    have coef1p5p4p1 : classSum 620448401733239439360000 beta1 21 14 1 [5, 4, 1] = 0 := by
      decide +kernel
    have coef1p5p4p2 : classSum 620448401733239439360000 beta1 21 13 2 [5, 4, 2] = 31411226211425361100800 := by
      decide +kernel
    have coef1p5p4p3 : classSum 620448401733239439360000 beta1 21 12 3 [5, 4, 3] = 141421816172182081536000 := by
      have coef1p5p4p3p1 : classSum 620448401733239439360000 beta1 20 11 1 [5, 4, 3, 1] = 77213379911005578240000 := by
        decide +kernel
      have coef1p5p4p3p2 : classSum 620448401733239439360000 beta1 20 10 2 [5, 4, 3, 2] = -97885446977590272000 := by
        decide +kernel
      have coef1p5p4p3p3 : classSum 620448401733239439360000 beta1 20 9 3 [5, 4, 3, 3] = 64306321708154093568000 := by
        have coef1p5p4p3p3p1 : classSum 620448401733239439360000 beta1 19 8 1 [5, 4, 3, 3, 1] = -2495836677754080460800 := by
          decide +kernel
        have coef1p5p4p3p3p2 : classSum 620448401733239439360000 beta1 19 7 2 [5, 4, 3, 3, 2] = -4472809245299146752000 := by
          decide +kernel
        have coef1p5p4p3p3p3 : classSum 620448401733239439360000 beta1 19 6 3 [5, 4, 3, 3, 3] = 71274967631207320780800 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 8 1 [5, 4, 3, 3, 1], classSum 620448401733239439360000 beta1 19 7 2 [5, 4, 3, 3, 2], classSum 620448401733239439360000 beta1 19 6 3 [5, 4, 3, 3, 3]] : List ℤ).sum = 64306321708154093568000
        refine (sumConsEq coef1p5p4p3p3p1 (sumConsEq coef1p5p4p3p3p2 (sumConsEq coef1p5p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 11 1 [5, 4, 3, 1], classSum 620448401733239439360000 beta1 20 10 2 [5, 4, 3, 2], classSum 620448401733239439360000 beta1 20 9 3 [5, 4, 3, 3]] : List ℤ).sum = 141421816172182081536000
      refine (sumConsEq coef1p5p4p3p1 (sumConsEq coef1p5p4p3p2 (sumConsEq coef1p5p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p5p4p4 : classSum 620448401733239439360000 beta1 21 11 4 [5, 4, 4] = -57336079981598466048000 := by
      have coef1p5p4p4p1 : classSum 620448401733239439360000 beta1 20 10 1 [5, 4, 4, 1] = -2204025484620960000000 := by
        decide +kernel
      have coef1p5p4p4p2 : classSum 620448401733239439360000 beta1 20 9 2 [5, 4, 4, 2] = -6897525805354734950400 := by
        decide +kernel
      have coef1p5p4p4p3 : classSum 620448401733239439360000 beta1 20 8 3 [5, 4, 4, 3] = -8348560008771664281600 := by
        have coef1p5p4p4p3p1 : classSum 620448401733239439360000 beta1 19 7 1 [5, 4, 4, 3, 1] = -7634038990571926732800 := by
          decide +kernel
        have coef1p5p4p4p3p2 : classSum 620448401733239439360000 beta1 19 6 2 [5, 4, 4, 3, 2] = 377008577442072576000 := by
          decide +kernel
        have coef1p5p4p4p3p3 : classSum 620448401733239439360000 beta1 19 5 3 [5, 4, 4, 3, 3] = -1091529595641810124800 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 7 1 [5, 4, 4, 3, 1], classSum 620448401733239439360000 beta1 19 6 2 [5, 4, 4, 3, 2], classSum 620448401733239439360000 beta1 19 5 3 [5, 4, 4, 3, 3]] : List ℤ).sum = -8348560008771664281600
        refine (sumConsEq coef1p5p4p4p3p1 (sumConsEq coef1p5p4p4p3p2 (sumConsEq coef1p5p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef1p5p4p4p4 : classSum 620448401733239439360000 beta1 20 7 4 [5, 4, 4, 4] = -39885968682851106816000 := by
        have coef1p5p4p4p4p1 : classSum 620448401733239439360000 beta1 19 6 1 [5, 4, 4, 4, 1] = -28252561150352867328000 := by
          decide +kernel
        have coef1p5p4p4p4p2 : classSum 620448401733239439360000 beta1 19 5 2 [5, 4, 4, 4, 2] = -2908351883124559872000 := by
          decide +kernel
        have coef1p5p4p4p4p3 : classSum 620448401733239439360000 beta1 19 4 3 [5, 4, 4, 4, 3] = -2908351883124559872000 := by
          decide +kernel
        have coef1p5p4p4p4p4 : classSum 620448401733239439360000 beta1 19 3 4 [5, 4, 4, 4, 4] = -5816703766249119744000 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 6 1 [5, 4, 4, 4, 1], classSum 620448401733239439360000 beta1 19 5 2 [5, 4, 4, 4, 2], classSum 620448401733239439360000 beta1 19 4 3 [5, 4, 4, 4, 3], classSum 620448401733239439360000 beta1 19 3 4 [5, 4, 4, 4, 4]] : List ℤ).sum = -39885968682851106816000
        refine (sumConsEq coef1p5p4p4p4p1 (sumConsEq coef1p5p4p4p4p2 (sumConsEq coef1p5p4p4p4p3 (sumConsEq coef1p5p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 10 1 [5, 4, 4, 1], classSum 620448401733239439360000 beta1 20 9 2 [5, 4, 4, 2], classSum 620448401733239439360000 beta1 20 8 3 [5, 4, 4, 3], classSum 620448401733239439360000 beta1 20 7 4 [5, 4, 4, 4]] : List ℤ).sum = -57336079981598466048000
      refine (sumConsEq coef1p5p4p4p1 (sumConsEq coef1p5p4p4p2 (sumConsEq coef1p5p4p4p3 (sumConsEq coef1p5p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 14 1 [5, 4, 1], classSum 620448401733239439360000 beta1 21 13 2 [5, 4, 2], classSum 620448401733239439360000 beta1 21 12 3 [5, 4, 3], classSum 620448401733239439360000 beta1 21 11 4 [5, 4, 4]] : List ℤ).sum = 115496962402008976588800
    refine (sumConsEq coef1p5p4p1 (sumConsEq coef1p5p4p2 (sumConsEq coef1p5p4p3 (sumConsEq coef1p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p5p5 : classSum 620448401733239439360000 beta1 22 14 5 [5, 5] = 1884626792845708445614080 := by
    have coef1p5p5p1 : classSum 620448401733239439360000 beta1 21 13 1 [5, 5, 1] = 1900483921082263534617600 := by
      decide +kernel
    have coef1p5p5p2 : classSum 620448401733239439360000 beta1 21 12 2 [5, 5, 2] = 43669397226823821573120 := by
      decide +kernel
    have coef1p5p5p3 : classSum 620448401733239439360000 beta1 21 11 3 [5, 5, 3] = -10621896083905359052800 := by
      have coef1p5p5p3p1 : classSum 620448401733239439360000 beta1 20 10 1 [5, 5, 3, 1] = 6065478133676881920000 := by
        decide +kernel
      have coef1p5p5p3p2 : classSum 620448401733239439360000 beta1 20 9 2 [5, 5, 3, 2] = -60033409648723476725760 := by
        decide +kernel
      have coef1p5p5p3p3 : classSum 620448401733239439360000 beta1 20 8 3 [5, 5, 3, 3] = 43346035431141235752960 := by
        have coef1p5p5p3p3p1 : classSum 620448401733239439360000 beta1 19 7 1 [5, 5, 3, 3, 1] = 12162758351437312819200 := by
          decide +kernel
        have coef1p5p5p3p3p2 : classSum 620448401733239439360000 beta1 19 6 2 [5, 5, 3, 3, 2] = 38215025632680636579840 := by
          decide +kernel
        have coef1p5p5p3p3p3 : classSum 620448401733239439360000 beta1 19 5 3 [5, 5, 3, 3, 3] = -7031748552976713646080 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 7 1 [5, 5, 3, 3, 1], classSum 620448401733239439360000 beta1 19 6 2 [5, 5, 3, 3, 2], classSum 620448401733239439360000 beta1 19 5 3 [5, 5, 3, 3, 3]] : List ℤ).sum = 43346035431141235752960
        refine (sumConsEq coef1p5p5p3p3p1 (sumConsEq coef1p5p5p3p3p2 (sumConsEq coef1p5p5p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 10 1 [5, 5, 3, 1], classSum 620448401733239439360000 beta1 20 9 2 [5, 5, 3, 2], classSum 620448401733239439360000 beta1 20 8 3 [5, 5, 3, 3]] : List ℤ).sum = -10621896083905359052800
      refine (sumConsEq coef1p5p5p3p1 (sumConsEq coef1p5p5p3p2 (sumConsEq coef1p5p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p5p5p4 : classSum 620448401733239439360000 beta1 21 10 4 [5, 5, 4] = -55286384368729728614400 := by
      have coef1p5p5p4p1 : classSum 620448401733239439360000 beta1 20 9 1 [5, 5, 4, 1] = -56382979215667104000000 := by
        decide +kernel
      have coef1p5p5p4p2 : classSum 620448401733239439360000 beta1 20 8 2 [5, 5, 4, 2] = -8382477957320449382400 := by
        decide +kernel
      have coef1p5p5p4p3 : classSum 620448401733239439360000 beta1 20 7 3 [5, 5, 4, 3] = -2154334728240414720000 := by
        decide +kernel
      have coef1p5p5p4p4 : classSum 620448401733239439360000 beta1 20 6 4 [5, 5, 4, 4] = 11633407532498239488000 := by
        have coef1p5p5p4p4p1 : classSum 620448401733239439360000 beta1 19 5 1 [5, 5, 4, 4, 1] = 9088599634764249600000 := by
          decide +kernel
        have coef1p5p5p4p4p2 : classSum 620448401733239439360000 beta1 19 4 2 [5, 5, 4, 4, 2] = 1381467144484165939200 := by
          decide +kernel
        have coef1p5p5p4p4p3 : classSum 620448401733239439360000 beta1 19 3 3 [5, 5, 4, 4, 3] = 1163340753249823948800 := by
          decide +kernel
        have coef1p5p5p4p4p4 : classSum 620448401733239439360000 beta1 19 2 4 [5, 5, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 5 1 [5, 5, 4, 4, 1], classSum 620448401733239439360000 beta1 19 4 2 [5, 5, 4, 4, 2], classSum 620448401733239439360000 beta1 19 3 3 [5, 5, 4, 4, 3], classSum 620448401733239439360000 beta1 19 2 4 [5, 5, 4, 4, 4]] : List ℤ).sum = 11633407532498239488000
        refine (sumConsEq coef1p5p5p4p4p1 (sumConsEq coef1p5p5p4p4p2 (sumConsEq coef1p5p5p4p4p3 (sumConsEq coef1p5p5p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 9 1 [5, 5, 4, 1], classSum 620448401733239439360000 beta1 20 8 2 [5, 5, 4, 2], classSum 620448401733239439360000 beta1 20 7 3 [5, 5, 4, 3], classSum 620448401733239439360000 beta1 20 6 4 [5, 5, 4, 4]] : List ℤ).sum = -55286384368729728614400
      refine (sumConsEq coef1p5p5p4p1 (sumConsEq coef1p5p5p4p2 (sumConsEq coef1p5p5p4p3 (sumConsEq coef1p5p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef1p5p5p5 : classSum 620448401733239439360000 beta1 21 9 5 [5, 5, 5] = 6381754989256177090560 := by
      have coef1p5p5p5p1 : classSum 620448401733239439360000 beta1 20 8 1 [5, 5, 5, 1] = 42545033261707847270400 := by
        decide +kernel
      have coef1p5p5p5p2 : classSum 620448401733239439360000 beta1 20 7 2 [5, 5, 5, 2] = -11345342203122092605440 := by
        decide +kernel
      have coef1p5p5p5p3 : classSum 620448401733239439360000 beta1 20 6 3 [5, 5, 5, 3] = -24817936069329577574400 := by
        decide +kernel
      have coef1p5p5p5p4 : classSum 620448401733239439360000 beta1 20 5 4 [5, 5, 5, 4] = 0 := by
        decide +kernel
      have coef1p5p5p5p5 : classSum 620448401733239439360000 beta1 20 4 5 [5, 5, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 8 1 [5, 5, 5, 1], classSum 620448401733239439360000 beta1 20 7 2 [5, 5, 5, 2], classSum 620448401733239439360000 beta1 20 6 3 [5, 5, 5, 3], classSum 620448401733239439360000 beta1 20 5 4 [5, 5, 5, 4], classSum 620448401733239439360000 beta1 20 4 5 [5, 5, 5, 5]] : List ℤ).sum = 6381754989256177090560
      refine (sumConsEq coef1p5p5p5p1 (sumConsEq coef1p5p5p5p2 (sumConsEq coef1p5p5p5p3 (sumConsEq coef1p5p5p5p4 (sumConsEq coef1p5p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 13 1 [5, 5, 1], classSum 620448401733239439360000 beta1 21 12 2 [5, 5, 2], classSum 620448401733239439360000 beta1 21 11 3 [5, 5, 3], classSum 620448401733239439360000 beta1 21 10 4 [5, 5, 4], classSum 620448401733239439360000 beta1 21 9 5 [5, 5, 5]] : List ℤ).sum = 1884626792845708445614080
    refine (sumConsEq coef1p5p5p1 (sumConsEq coef1p5p5p2 (sumConsEq coef1p5p5p3 (sumConsEq coef1p5p5p4 (sumConsEq coef1p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  change ([classSum 620448401733239439360000 beta1 22 18 1 [5, 1], classSum 620448401733239439360000 beta1 22 17 2 [5, 2], classSum 620448401733239439360000 beta1 22 16 3 [5, 3], classSum 620448401733239439360000 beta1 22 15 4 [5, 4], classSum 620448401733239439360000 beta1 22 14 5 [5, 5]] : List ℤ).sum = -426799561681165041008640
  refine (sumConsEq coef1p5p1 (sumConsEq coef1p5p2 (sumConsEq coef1p5p3 (sumConsEq coef1p5p4 (sumConsEq coef1p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p6 :
    classSum 620448401733239439360000 beta1 23 18 6 [6] = -16934794431752252030976000 := by
  have coef1p6p1 : classSum 620448401733239439360000 beta1 22 17 1 [6, 1] = -16145809280828324282465280 := by
    decide +kernel
  have coef1p6p2 : classSum 620448401733239439360000 beta1 22 16 2 [6, 2] = 727088178568054343040000 := by
    have coef1p6p2p1 : classSum 620448401733239439360000 beta1 21 15 1 [6, 2, 1] = 509374269293176532044800 := by
      decide +kernel
    have coef1p6p2p2 : classSum 620448401733239439360000 beta1 21 14 2 [6, 2, 2] = 217713909274877810995200 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 15 1 [6, 2, 1], classSum 620448401733239439360000 beta1 21 14 2 [6, 2, 2]] : List ℤ).sum = 727088178568054343040000
    refine (sumConsEq coef1p6p2p1 (sumConsEq coef1p6p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef1p6p3 : classSum 620448401733239439360000 beta1 22 15 3 [6, 3] = -1031434189027018396139520 := by
    have coef1p6p3p1 : classSum 620448401733239439360000 beta1 21 14 1 [6, 3, 1] = -990547309590268925214720 := by
      decide +kernel
    have coef1p6p3p2 : classSum 620448401733239439360000 beta1 21 13 2 [6, 3, 2] = -234185493813497081856000 := by
      decide +kernel
    have coef1p6p3p3 : classSum 620448401733239439360000 beta1 21 12 3 [6, 3, 3] = 193298614376747610931200 := by
      have coef1p6p3p3p1 : classSum 620448401733239439360000 beta1 20 11 1 [6, 3, 3, 1] = 82213402738410226483200 := by
        decide +kernel
      have coef1p6p3p3p2 : classSum 620448401733239439360000 beta1 20 10 2 [6, 3, 3, 2] = -10057551573877936128000 := by
        decide +kernel
      have coef1p6p3p3p3 : classSum 620448401733239439360000 beta1 20 9 3 [6, 3, 3, 3] = 121142763212215320576000 := by
        have coef1p6p3p3p3p1 : classSum 620448401733239439360000 beta1 19 8 1 [6, 3, 3, 3, 1] = 13965940318506688512000 := by
          decide +kernel
        have coef1p6p3p3p3p2 : classSum 620448401733239439360000 beta1 19 7 2 [6, 3, 3, 3, 2] = 1981456015480381440000 := by
          decide +kernel
        have coef1p6p3p3p3p3 : classSum 620448401733239439360000 beta1 19 6 3 [6, 3, 3, 3, 3] = 105195366878228250624000 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 8 1 [6, 3, 3, 3, 1], classSum 620448401733239439360000 beta1 19 7 2 [6, 3, 3, 3, 2], classSum 620448401733239439360000 beta1 19 6 3 [6, 3, 3, 3, 3]] : List ℤ).sum = 121142763212215320576000
        refine (sumConsEq coef1p6p3p3p3p1 (sumConsEq coef1p6p3p3p3p2 (sumConsEq coef1p6p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 11 1 [6, 3, 3, 1], classSum 620448401733239439360000 beta1 20 10 2 [6, 3, 3, 2], classSum 620448401733239439360000 beta1 20 9 3 [6, 3, 3, 3]] : List ℤ).sum = 193298614376747610931200
      refine (sumConsEq coef1p6p3p3p1 (sumConsEq coef1p6p3p3p2 (sumConsEq coef1p6p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 14 1 [6, 3, 1], classSum 620448401733239439360000 beta1 21 13 2 [6, 3, 2], classSum 620448401733239439360000 beta1 21 12 3 [6, 3, 3]] : List ℤ).sum = -1031434189027018396139520
    refine (sumConsEq coef1p6p3p1 (sumConsEq coef1p6p3p2 (sumConsEq coef1p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p6p4 : classSum 620448401733239439360000 beta1 22 14 4 [6, 4] = -100650518503392175718400 := by
    have coef1p6p4p1 : classSum 620448401733239439360000 beta1 21 13 1 [6, 4, 1] = -19282891621254112051200 := by
      decide +kernel
    have coef1p6p4p2 : classSum 620448401733239439360000 beta1 21 12 2 [6, 4, 2] = -8969213585240926617600 := by
      decide +kernel
    have coef1p6p4p3 : classSum 620448401733239439360000 beta1 21 11 3 [6, 4, 3] = -77568816644674132377600 := by
      have coef1p6p4p3p1 : classSum 620448401733239439360000 beta1 20 10 1 [6, 4, 3, 1] = -73559360344893360537600 := by
        decide +kernel
      have coef1p6p4p3p2 : classSum 620448401733239439360000 beta1 20 9 2 [6, 4, 3, 2] = -11094823850438135808000 := by
        decide +kernel
      have coef1p6p4p3p3 : classSum 620448401733239439360000 beta1 20 8 3 [6, 4, 3, 3] = 7085367550657363968000 := by
        have coef1p6p4p3p3p1 : classSum 620448401733239439360000 beta1 19 7 1 [6, 4, 3, 3, 1] = -1388349047088267264000 := by
          decide +kernel
        have coef1p6p4p3p3p2 : classSum 620448401733239439360000 beta1 19 6 2 [6, 4, 3, 3, 2] = -3590557880400691200000 := by
          decide +kernel
        have coef1p6p4p3p3p3 : classSum 620448401733239439360000 beta1 19 5 3 [6, 4, 3, 3, 3] = 12064274478146322432000 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 7 1 [6, 4, 3, 3, 1], classSum 620448401733239439360000 beta1 19 6 2 [6, 4, 3, 3, 2], classSum 620448401733239439360000 beta1 19 5 3 [6, 4, 3, 3, 3]] : List ℤ).sum = 7085367550657363968000
        refine (sumConsEq coef1p6p4p3p3p1 (sumConsEq coef1p6p4p3p3p2 (sumConsEq coef1p6p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 10 1 [6, 4, 3, 1], classSum 620448401733239439360000 beta1 20 9 2 [6, 4, 3, 2], classSum 620448401733239439360000 beta1 20 8 3 [6, 4, 3, 3]] : List ℤ).sum = -77568816644674132377600
      refine (sumConsEq coef1p6p4p3p1 (sumConsEq coef1p6p4p3p2 (sumConsEq coef1p6p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p6p4p4 : classSum 620448401733239439360000 beta1 21 10 4 [6, 4, 4] = 5170403347776995328000 := by
      have coef1p6p4p4p1 : classSum 620448401733239439360000 beta1 20 9 1 [6, 4, 4, 1] = -16381920329328153600000 := by
        decide +kernel
      have coef1p6p4p4p2 : classSum 620448401733239439360000 beta1 20 8 2 [6, 4, 4, 2] = 14945697177167877120000 := by
        decide +kernel
      have coef1p6p4p4p3 : classSum 620448401733239439360000 beta1 20 7 3 [6, 4, 4, 3] = 6606626499937271808000 := by
        decide +kernel
      have coef1p6p4p4p4 : classSum 620448401733239439360000 beta1 20 6 4 [6, 4, 4, 4] = 0 := by
        have coef1p6p4p4p4p1 : classSum 620448401733239439360000 beta1 19 5 1 [6, 4, 4, 4, 1] = 0 := by
          decide +kernel
        have coef1p6p4p4p4p2 : classSum 620448401733239439360000 beta1 19 4 2 [6, 4, 4, 4, 2] = 0 := by
          decide +kernel
        have coef1p6p4p4p4p3 : classSum 620448401733239439360000 beta1 19 3 3 [6, 4, 4, 4, 3] = 0 := by
          decide +kernel
        have coef1p6p4p4p4p4 : classSum 620448401733239439360000 beta1 19 2 4 [6, 4, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 5 1 [6, 4, 4, 4, 1], classSum 620448401733239439360000 beta1 19 4 2 [6, 4, 4, 4, 2], classSum 620448401733239439360000 beta1 19 3 3 [6, 4, 4, 4, 3], classSum 620448401733239439360000 beta1 19 2 4 [6, 4, 4, 4, 4]] : List ℤ).sum = 0
        refine (sumConsEq coef1p6p4p4p4p1 (sumConsEq coef1p6p4p4p4p2 (sumConsEq coef1p6p4p4p4p3 (sumConsEq coef1p6p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 9 1 [6, 4, 4, 1], classSum 620448401733239439360000 beta1 20 8 2 [6, 4, 4, 2], classSum 620448401733239439360000 beta1 20 7 3 [6, 4, 4, 3], classSum 620448401733239439360000 beta1 20 6 4 [6, 4, 4, 4]] : List ℤ).sum = 5170403347776995328000
      refine (sumConsEq coef1p6p4p4p1 (sumConsEq coef1p6p4p4p2 (sumConsEq coef1p6p4p4p3 (sumConsEq coef1p6p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 13 1 [6, 4, 1], classSum 620448401733239439360000 beta1 21 12 2 [6, 4, 2], classSum 620448401733239439360000 beta1 21 11 3 [6, 4, 3], classSum 620448401733239439360000 beta1 21 10 4 [6, 4, 4]] : List ℤ).sum = -100650518503392175718400
    refine (sumConsEq coef1p6p4p1 (sumConsEq coef1p6p4p2 (sumConsEq coef1p6p4p3 (sumConsEq coef1p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p6p5 : classSum 620448401733239439360000 beta1 22 13 5 [6, 5] = -452927333265264790732800 := by
    have coef1p6p5p1 : classSum 620448401733239439360000 beta1 21 12 1 [6, 5, 1] = -531614489004421058396160 := by
      decide +kernel
    have coef1p6p5p2 : classSum 620448401733239439360000 beta1 21 11 2 [6, 5, 2] = 22385931531671509401600 := by
      decide +kernel
    have coef1p6p5p3 : classSum 620448401733239439360000 beta1 21 10 3 [6, 5, 3] = 96630370320145321820160 := by
      have coef1p6p5p3p1 : classSum 620448401733239439360000 beta1 20 9 1 [6, 5, 3, 1] = -11152192986349426851840 := by
        decide +kernel
      have coef1p6p5p3p2 : classSum 620448401733239439360000 beta1 20 8 2 [6, 5, 3, 2] = 121493706999118188134400 := by
        decide +kernel
      have coef1p6p5p3p3 : classSum 620448401733239439360000 beta1 20 7 3 [6, 5, 3, 3] = -13711143692623439462400 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 9 1 [6, 5, 3, 1], classSum 620448401733239439360000 beta1 20 8 2 [6, 5, 3, 2], classSum 620448401733239439360000 beta1 20 7 3 [6, 5, 3, 3]] : List ℤ).sum = 96630370320145321820160
      refine (sumConsEq coef1p6p5p3p1 (sumConsEq coef1p6p5p3p2 (sumConsEq coef1p6p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p6p5p4 : classSum 620448401733239439360000 beta1 21 9 4 [6, 5, 4] = -17579371382441784115200 := by
      have coef1p6p5p4p1 : classSum 620448401733239439360000 beta1 20 8 1 [6, 5, 4, 1] = -15013319350582090137600 := by
        decide +kernel
      have coef1p6p5p4p2 : classSum 620448401733239439360000 beta1 20 7 2 [6, 5, 4, 2] = 344693556518466355200 := by
        decide +kernel
      have coef1p6p5p4p3 : classSum 620448401733239439360000 beta1 20 6 3 [6, 5, 4, 3] = -2910745588378160332800 := by
        decide +kernel
      have coef1p6p5p4p4 : classSum 620448401733239439360000 beta1 20 5 4 [6, 5, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 8 1 [6, 5, 4, 1], classSum 620448401733239439360000 beta1 20 7 2 [6, 5, 4, 2], classSum 620448401733239439360000 beta1 20 6 3 [6, 5, 4, 3], classSum 620448401733239439360000 beta1 20 5 4 [6, 5, 4, 4]] : List ℤ).sum = -17579371382441784115200
      refine (sumConsEq coef1p6p5p4p1 (sumConsEq coef1p6p5p4p2 (sumConsEq coef1p6p5p4p3 (sumConsEq coef1p6p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef1p6p5p5 : classSum 620448401733239439360000 beta1 21 8 5 [6, 5, 5] = -22749774730218779443200 := by
      have coef1p6p5p5p1 : classSum 620448401733239439360000 beta1 20 7 1 [6, 5, 5, 1] = 562999475646828380160 := by
        decide +kernel
      have coef1p6p5p5p2 : classSum 620448401733239439360000 beta1 20 6 2 [6, 5, 5, 2] = -14821822930294053273600 := by
        decide +kernel
      have coef1p6p5p5p3 : classSum 620448401733239439360000 beta1 20 5 3 [6, 5, 5, 3] = -6939830271238455951360 := by
        decide +kernel
      have coef1p6p5p5p4 : classSum 620448401733239439360000 beta1 20 4 4 [6, 5, 5, 4] = -1551121004333098598400 := by
        decide +kernel
      have coef1p6p5p5p5 : classSum 620448401733239439360000 beta1 20 3 5 [6, 5, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 7 1 [6, 5, 5, 1], classSum 620448401733239439360000 beta1 20 6 2 [6, 5, 5, 2], classSum 620448401733239439360000 beta1 20 5 3 [6, 5, 5, 3], classSum 620448401733239439360000 beta1 20 4 4 [6, 5, 5, 4], classSum 620448401733239439360000 beta1 20 3 5 [6, 5, 5, 5]] : List ℤ).sum = -22749774730218779443200
      refine (sumConsEq coef1p6p5p5p1 (sumConsEq coef1p6p5p5p2 (sumConsEq coef1p6p5p5p3 (sumConsEq coef1p6p5p5p4 (sumConsEq coef1p6p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 12 1 [6, 5, 1], classSum 620448401733239439360000 beta1 21 11 2 [6, 5, 2], classSum 620448401733239439360000 beta1 21 10 3 [6, 5, 3], classSum 620448401733239439360000 beta1 21 9 4 [6, 5, 4], classSum 620448401733239439360000 beta1 21 8 5 [6, 5, 5]] : List ℤ).sum = -452927333265264790732800
    refine (sumConsEq coef1p6p5p1 (sumConsEq coef1p6p5p2 (sumConsEq coef1p6p5p3 (sumConsEq coef1p6p5p4 (sumConsEq coef1p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef1p6p6 : classSum 620448401733239439360000 beta1 22 12 6 [6, 6] = 68938711303693271040000 := by
    have coef1p6p6p1 : classSum 620448401733239439360000 beta1 21 11 1 [6, 6, 1] = 47166798415476579840000 := by
      decide +kernel
    have coef1p6p6p2 : classSum 620448401733239439360000 beta1 21 10 2 [6, 6, 2] = 56992626022443471360000 := by
      decide +kernel
    have coef1p6p6p3 : classSum 620448401733239439360000 beta1 21 9 3 [6, 6, 3] = -15293116898002944000000 := by
      have coef1p6p6p3p1 : classSum 620448401733239439360000 beta1 20 8 1 [6, 6, 3, 1] = -5259502376661012480000 := by
        decide +kernel
      have coef1p6p6p3p2 : classSum 620448401733239439360000 beta1 20 7 2 [6, 6, 3, 2] = 179527894020034560000 := by
        decide +kernel
      have coef1p6p6p3p3 : classSum 620448401733239439360000 beta1 20 6 3 [6, 6, 3, 3] = -10213142415361966080000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 8 1 [6, 6, 3, 1], classSum 620448401733239439360000 beta1 20 7 2 [6, 6, 3, 2], classSum 620448401733239439360000 beta1 20 6 3 [6, 6, 3, 3]] : List ℤ).sum = -15293116898002944000000
      refine (sumConsEq coef1p6p6p3p1 (sumConsEq coef1p6p6p3p2 (sumConsEq coef1p6p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p6p6p4 : classSum 620448401733239439360000 beta1 21 8 4 [6, 6, 4] = -19927596236223836160000 := by
      have coef1p6p6p4p1 : classSum 620448401733239439360000 beta1 20 7 1 [6, 6, 4, 1] = -7225997734306391040000 := by
        decide +kernel
      have coef1p6p6p4p2 : classSum 620448401733239439360000 beta1 20 6 2 [6, 6, 4, 2] = -1570869072675302400000 := by
        decide +kernel
      have coef1p6p6p4p3 : classSum 620448401733239439360000 beta1 20 5 3 [6, 6, 4, 3] = -1436223152160276480000 := by
        decide +kernel
      have coef1p6p6p4p4 : classSum 620448401733239439360000 beta1 20 4 4 [6, 6, 4, 4] = -9694506277081866240000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 7 1 [6, 6, 4, 1], classSum 620448401733239439360000 beta1 20 6 2 [6, 6, 4, 2], classSum 620448401733239439360000 beta1 20 5 3 [6, 6, 4, 3], classSum 620448401733239439360000 beta1 20 4 4 [6, 6, 4, 4]] : List ℤ).sum = -19927596236223836160000
      refine (sumConsEq coef1p6p6p4p1 (sumConsEq coef1p6p6p4p2 (sumConsEq coef1p6p6p4p3 (sumConsEq coef1p6p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef1p6p6p5 : classSum 620448401733239439360000 beta1 21 7 5 [6, 6, 5] = 0 := by
      have coef1p6p6p5p1 : classSum 620448401733239439360000 beta1 20 6 1 [6, 6, 5, 1] = 0 := by
        decide +kernel
      have coef1p6p6p5p2 : classSum 620448401733239439360000 beta1 20 5 2 [6, 6, 5, 2] = 0 := by
        decide +kernel
      have coef1p6p6p5p3 : classSum 620448401733239439360000 beta1 20 4 3 [6, 6, 5, 3] = 0 := by
        decide +kernel
      have coef1p6p6p5p4 : classSum 620448401733239439360000 beta1 20 3 4 [6, 6, 5, 4] = 0 := by
        decide +kernel
      have coef1p6p6p5p5 : classSum 620448401733239439360000 beta1 20 2 5 [6, 6, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 6 1 [6, 6, 5, 1], classSum 620448401733239439360000 beta1 20 5 2 [6, 6, 5, 2], classSum 620448401733239439360000 beta1 20 4 3 [6, 6, 5, 3], classSum 620448401733239439360000 beta1 20 3 4 [6, 6, 5, 4], classSum 620448401733239439360000 beta1 20 2 5 [6, 6, 5, 5]] : List ℤ).sum = 0
      refine (sumConsEq coef1p6p6p5p1 (sumConsEq coef1p6p6p5p2 (sumConsEq coef1p6p6p5p3 (sumConsEq coef1p6p6p5p4 (sumConsEq coef1p6p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef1p6p6p6 : classSum 620448401733239439360000 beta1 21 6 6 [6, 6, 6] = 0 := by
      have coef1p6p6p6p1 : classSum 620448401733239439360000 beta1 20 5 1 [6, 6, 6, 1] = 0 := by
        decide +kernel
      have coef1p6p6p6p2 : classSum 620448401733239439360000 beta1 20 4 2 [6, 6, 6, 2] = 0 := by
        decide +kernel
      have coef1p6p6p6p3 : classSum 620448401733239439360000 beta1 20 3 3 [6, 6, 6, 3] = 0 := by
        decide +kernel
      have coef1p6p6p6p4 : classSum 620448401733239439360000 beta1 20 2 4 [6, 6, 6, 4] = 0 := by
        decide +kernel
      have coef1p6p6p6p5 : classSum 620448401733239439360000 beta1 20 1 5 [6, 6, 6, 5] = 0 := by
        decide +kernel
      have coef1p6p6p6p6 : classSum 620448401733239439360000 beta1 20 0 6 [6, 6, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 5 1 [6, 6, 6, 1], classSum 620448401733239439360000 beta1 20 4 2 [6, 6, 6, 2], classSum 620448401733239439360000 beta1 20 3 3 [6, 6, 6, 3], classSum 620448401733239439360000 beta1 20 2 4 [6, 6, 6, 4], classSum 620448401733239439360000 beta1 20 1 5 [6, 6, 6, 5], classSum 620448401733239439360000 beta1 20 0 6 [6, 6, 6, 6]] : List ℤ).sum = 0
      refine (sumConsEq coef1p6p6p6p1 (sumConsEq coef1p6p6p6p2 (sumConsEq coef1p6p6p6p3 (sumConsEq coef1p6p6p6p4 (sumConsEq coef1p6p6p6p5 (sumConsEq coef1p6p6p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 11 1 [6, 6, 1], classSum 620448401733239439360000 beta1 21 10 2 [6, 6, 2], classSum 620448401733239439360000 beta1 21 9 3 [6, 6, 3], classSum 620448401733239439360000 beta1 21 8 4 [6, 6, 4], classSum 620448401733239439360000 beta1 21 7 5 [6, 6, 5], classSum 620448401733239439360000 beta1 21 6 6 [6, 6, 6]] : List ℤ).sum = 68938711303693271040000
    refine (sumConsEq coef1p6p6p1 (sumConsEq coef1p6p6p2 (sumConsEq coef1p6p6p3 (sumConsEq coef1p6p6p4 (sumConsEq coef1p6p6p5 (sumConsEq coef1p6p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  change ([classSum 620448401733239439360000 beta1 22 17 1 [6, 1], classSum 620448401733239439360000 beta1 22 16 2 [6, 2], classSum 620448401733239439360000 beta1 22 15 3 [6, 3], classSum 620448401733239439360000 beta1 22 14 4 [6, 4], classSum 620448401733239439360000 beta1 22 13 5 [6, 5], classSum 620448401733239439360000 beta1 22 12 6 [6, 6]] : List ℤ).sum = -16934794431752252030976000
  refine (sumConsEq coef1p6p1 (sumConsEq coef1p6p2 (sumConsEq coef1p6p3 (sumConsEq coef1p6p4 (sumConsEq coef1p6p5 (sumConsEq coef1p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p7 :
    classSum 620448401733239439360000 beta1 23 17 7 [7] = 3200725881957187584000000 := by
  have coef1p7p1 : classSum 620448401733239439360000 beta1 22 16 1 [7, 1] = 9602286707642355367280640 := by
    decide +kernel
  have coef1p7p2 : classSum 620448401733239439360000 beta1 22 15 2 [7, 2] = -6200445600998577204756480 := by
    decide +kernel
  have coef1p7p3 : classSum 620448401733239439360000 beta1 22 14 3 [7, 3] = -296608881374783270092800 := by
    have coef1p7p3p1 : classSum 620448401733239439360000 beta1 21 13 1 [7, 3, 1] = -110320389563905737216000 := by
      decide +kernel
    have coef1p7p3p2 : classSum 620448401733239439360000 beta1 21 12 2 [7, 3, 2] = -152072033018839860326400 := by
      decide +kernel
    have coef1p7p3p3 : classSum 620448401733239439360000 beta1 21 11 3 [7, 3, 3] = -34216458792037672550400 := by
      have coef1p7p3p3p1 : classSum 620448401733239439360000 beta1 20 10 1 [7, 3, 3, 1] = -40835243794850375270400 := by
        decide +kernel
      have coef1p7p3p3p2 : classSum 620448401733239439360000 beta1 20 9 2 [7, 3, 3, 2] = -11103752750987280384000 := by
        decide +kernel
      have coef1p7p3p3p3 : classSum 620448401733239439360000 beta1 20 8 3 [7, 3, 3, 3] = 17722537753799983104000 := by
        have coef1p7p3p3p3p1 : classSum 620448401733239439360000 beta1 19 7 1 [7, 3, 3, 3, 1] = -3790033318200729600000 := by
          decide +kernel
        have coef1p7p3p3p3p2 : classSum 620448401733239439360000 beta1 19 6 2 [7, 3, 3, 3, 2] = 1183554264280227840000 := by
          decide +kernel
        have coef1p7p3p3p3p3 : classSum 620448401733239439360000 beta1 19 5 3 [7, 3, 3, 3, 3] = 20329016807720484864000 := by
          decide +kernel
        change ([classSum 620448401733239439360000 beta1 19 7 1 [7, 3, 3, 3, 1], classSum 620448401733239439360000 beta1 19 6 2 [7, 3, 3, 3, 2], classSum 620448401733239439360000 beta1 19 5 3 [7, 3, 3, 3, 3]] : List ℤ).sum = 17722537753799983104000
        refine (sumConsEq coef1p7p3p3p3p1 (sumConsEq coef1p7p3p3p3p2 (sumConsEq coef1p7p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 620448401733239439360000 beta1 20 10 1 [7, 3, 3, 1], classSum 620448401733239439360000 beta1 20 9 2 [7, 3, 3, 2], classSum 620448401733239439360000 beta1 20 8 3 [7, 3, 3, 3]] : List ℤ).sum = -34216458792037672550400
      refine (sumConsEq coef1p7p3p3p1 (sumConsEq coef1p7p3p3p2 (sumConsEq coef1p7p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 13 1 [7, 3, 1], classSum 620448401733239439360000 beta1 21 12 2 [7, 3, 2], classSum 620448401733239439360000 beta1 21 11 3 [7, 3, 3]] : List ℤ).sum = -296608881374783270092800
    refine (sumConsEq coef1p7p3p1 (sumConsEq coef1p7p3p2 (sumConsEq coef1p7p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p7p4 : classSum 620448401733239439360000 beta1 22 13 4 [7, 4] = -49001882204348404531200 := by
    have coef1p7p4p1 : classSum 620448401733239439360000 beta1 21 12 1 [7, 4, 1] = -82640964091089051648000 := by
      decide +kernel
    have coef1p7p4p2 : classSum 620448401733239439360000 beta1 21 11 2 [7, 4, 2] = -4622586802595861299200 := by
      decide +kernel
    have coef1p7p4p3 : classSum 620448401733239439360000 beta1 21 10 3 [7, 4, 3] = 8654954281232523264000 := by
      have coef1p7p4p3p1 : classSum 620448401733239439360000 beta1 20 9 1 [7, 4, 3, 1] = -9896688881537762304000 := by
        decide +kernel
      have coef1p7p4p3p2 : classSum 620448401733239439360000 beta1 20 8 2 [7, 4, 3, 2] = -7874862836978801664000 := by
        decide +kernel
      have coef1p7p4p3p3 : classSum 620448401733239439360000 beta1 20 7 3 [7, 4, 3, 3] = 26426505999749087232000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 9 1 [7, 4, 3, 1], classSum 620448401733239439360000 beta1 20 8 2 [7, 4, 3, 2], classSum 620448401733239439360000 beta1 20 7 3 [7, 4, 3, 3]] : List ℤ).sum = 8654954281232523264000
      refine (sumConsEq coef1p7p4p3p1 (sumConsEq coef1p7p4p3p2 (sumConsEq coef1p7p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p7p4p4 : classSum 620448401733239439360000 beta1 21 9 4 [7, 4, 4] = 29606714408103985152000 := by
      have coef1p7p4p4p1 : classSum 620448401733239439360000 beta1 20 8 1 [7, 4, 4, 1] = 46916622970569031680000 := by
        decide +kernel
      have coef1p7p4p4p2 : classSum 620448401733239439360000 beta1 20 7 2 [7, 4, 4, 2] = -20127641603846160384000 := by
        decide +kernel
      have coef1p7p4p4p3 : classSum 620448401733239439360000 beta1 20 6 3 [7, 4, 4, 3] = -4660886086653468672000 := by
        decide +kernel
      have coef1p7p4p4p4 : classSum 620448401733239439360000 beta1 20 5 4 [7, 4, 4, 4] = 7478619128034582528000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 8 1 [7, 4, 4, 1], classSum 620448401733239439360000 beta1 20 7 2 [7, 4, 4, 2], classSum 620448401733239439360000 beta1 20 6 3 [7, 4, 4, 3], classSum 620448401733239439360000 beta1 20 5 4 [7, 4, 4, 4]] : List ℤ).sum = 29606714408103985152000
      refine (sumConsEq coef1p7p4p4p1 (sumConsEq coef1p7p4p4p2 (sumConsEq coef1p7p4p4p3 (sumConsEq coef1p7p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 12 1 [7, 4, 1], classSum 620448401733239439360000 beta1 21 11 2 [7, 4, 2], classSum 620448401733239439360000 beta1 21 10 3 [7, 4, 3], classSum 620448401733239439360000 beta1 21 9 4 [7, 4, 4]] : List ℤ).sum = -49001882204348404531200
    refine (sumConsEq coef1p7p4p1 (sumConsEq coef1p7p4p2 (sumConsEq coef1p7p4p3 (sumConsEq coef1p7p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p7p5 : classSum 620448401733239439360000 beta1 22 12 5 [7, 5] = 144495538892541096099840 := by
    have coef1p7p5p1 : classSum 620448401733239439360000 beta1 21 11 1 [7, 5, 1] = 88272110105798352814080 := by
      decide +kernel
    have coef1p7p5p2 : classSum 620448401733239439360000 beta1 21 10 2 [7, 5, 2] = 54560783914784754647040 := by
      decide +kernel
    have coef1p7p5p3 : classSum 620448401733239439360000 beta1 21 9 3 [7, 5, 3] = 11611978171180292505600 := by
      have coef1p7p5p3p1 : classSum 620448401733239439360000 beta1 20 8 1 [7, 5, 3, 1] = 3458334161630380032000 := by
        decide +kernel
      have coef1p7p5p3p2 : classSum 620448401733239439360000 beta1 20 7 2 [7, 5, 3, 2] = -1760399235076453171200 := by
        decide +kernel
      have coef1p7p5p3p3 : classSum 620448401733239439360000 beta1 20 6 3 [7, 5, 3, 3] = 9914043244626365644800 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 8 1 [7, 5, 3, 1], classSum 620448401733239439360000 beta1 20 7 2 [7, 5, 3, 2], classSum 620448401733239439360000 beta1 20 6 3 [7, 5, 3, 3]] : List ℤ).sum = 11611978171180292505600
      refine (sumConsEq coef1p7p5p3p1 (sumConsEq coef1p7p5p3p2 (sumConsEq coef1p7p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p7p5p4 : classSum 620448401733239439360000 beta1 21 8 4 [7, 5, 4] = -15622004400783350169600 := by
      have coef1p7p5p4p1 : classSum 620448401733239439360000 beta1 20 7 1 [7, 5, 4, 1] = -15834360252567048192000 := by
        decide +kernel
      have coef1p7p5p4p2 : classSum 620448401733239439360000 beta1 20 6 2 [7, 5, 4, 2] = -8158773377950484889600 := by
        decide +kernel
      have coef1p7p5p4p3 : classSum 620448401733239439360000 beta1 20 5 3 [7, 5, 4, 3] = -492419366454951936000 := by
        decide +kernel
      have coef1p7p5p4p4 : classSum 620448401733239439360000 beta1 20 4 4 [7, 5, 4, 4] = 8863548596189134848000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 7 1 [7, 5, 4, 1], classSum 620448401733239439360000 beta1 20 6 2 [7, 5, 4, 2], classSum 620448401733239439360000 beta1 20 5 3 [7, 5, 4, 3], classSum 620448401733239439360000 beta1 20 4 4 [7, 5, 4, 4]] : List ℤ).sum = -15622004400783350169600
      refine (sumConsEq coef1p7p5p4p1 (sumConsEq coef1p7p5p4p2 (sumConsEq coef1p7p5p4p3 (sumConsEq coef1p7p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef1p7p5p5 : classSum 620448401733239439360000 beta1 21 7 5 [7, 5, 5] = 5672671101561046302720 := by
      have coef1p7p5p5p1 : classSum 620448401733239439360000 beta1 20 6 1 [7, 5, 5, 1] = 1093170993529993297920 := by
        decide +kernel
      have coef1p7p5p5p2 : classSum 620448401733239439360000 beta1 20 5 2 [7, 5, 5, 2] = 5790851749510234767360 := by
        decide +kernel
      have coef1p7p5p5p3 : classSum 620448401733239439360000 beta1 20 4 3 [7, 5, 5, 3] = 6499935637205365555200 := by
        decide +kernel
      have coef1p7p5p5p4 : classSum 620448401733239439360000 beta1 20 3 4 [7, 5, 5, 4] = -1329532289428370227200 := by
        decide +kernel
      have coef1p7p5p5p5 : classSum 620448401733239439360000 beta1 20 2 5 [7, 5, 5, 5] = -6381754989256177090560 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 6 1 [7, 5, 5, 1], classSum 620448401733239439360000 beta1 20 5 2 [7, 5, 5, 2], classSum 620448401733239439360000 beta1 20 4 3 [7, 5, 5, 3], classSum 620448401733239439360000 beta1 20 3 4 [7, 5, 5, 4], classSum 620448401733239439360000 beta1 20 2 5 [7, 5, 5, 5]] : List ℤ).sum = 5672671101561046302720
      refine (sumConsEq coef1p7p5p5p1 (sumConsEq coef1p7p5p5p2 (sumConsEq coef1p7p5p5p3 (sumConsEq coef1p7p5p5p4 (sumConsEq coef1p7p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 11 1 [7, 5, 1], classSum 620448401733239439360000 beta1 21 10 2 [7, 5, 2], classSum 620448401733239439360000 beta1 21 9 3 [7, 5, 3], classSum 620448401733239439360000 beta1 21 8 4 [7, 5, 4], classSum 620448401733239439360000 beta1 21 7 5 [7, 5, 5]] : List ℤ).sum = 144495538892541096099840
    refine (sumConsEq coef1p7p5p1 (sumConsEq coef1p7p5p2 (sumConsEq coef1p7p5p3 (sumConsEq coef1p7p5p4 (sumConsEq coef1p7p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef1p7p6 : classSum 620448401733239439360000 beta1 22 11 6 [7, 6] = 0 := by
    have coef1p7p6p1 : classSum 620448401733239439360000 beta1 21 10 1 [7, 6, 1] = 0 := by
      decide +kernel
    have coef1p7p6p2 : classSum 620448401733239439360000 beta1 21 9 2 [7, 6, 2] = 0 := by
      decide +kernel
    have coef1p7p6p3 : classSum 620448401733239439360000 beta1 21 8 3 [7, 6, 3] = 0 := by
      have coef1p7p6p3p1 : classSum 620448401733239439360000 beta1 20 7 1 [7, 6, 3, 1] = 0 := by
        decide +kernel
      have coef1p7p6p3p2 : classSum 620448401733239439360000 beta1 20 6 2 [7, 6, 3, 2] = 0 := by
        decide +kernel
      have coef1p7p6p3p3 : classSum 620448401733239439360000 beta1 20 5 3 [7, 6, 3, 3] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 7 1 [7, 6, 3, 1], classSum 620448401733239439360000 beta1 20 6 2 [7, 6, 3, 2], classSum 620448401733239439360000 beta1 20 5 3 [7, 6, 3, 3]] : List ℤ).sum = 0
      refine (sumConsEq coef1p7p6p3p1 (sumConsEq coef1p7p6p3p2 (sumConsEq coef1p7p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p7p6p4 : classSum 620448401733239439360000 beta1 21 7 4 [7, 6, 4] = 0 := by
      have coef1p7p6p4p1 : classSum 620448401733239439360000 beta1 20 6 1 [7, 6, 4, 1] = 0 := by
        decide +kernel
      have coef1p7p6p4p2 : classSum 620448401733239439360000 beta1 20 5 2 [7, 6, 4, 2] = 0 := by
        decide +kernel
      have coef1p7p6p4p3 : classSum 620448401733239439360000 beta1 20 4 3 [7, 6, 4, 3] = 0 := by
        decide +kernel
      have coef1p7p6p4p4 : classSum 620448401733239439360000 beta1 20 3 4 [7, 6, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 6 1 [7, 6, 4, 1], classSum 620448401733239439360000 beta1 20 5 2 [7, 6, 4, 2], classSum 620448401733239439360000 beta1 20 4 3 [7, 6, 4, 3], classSum 620448401733239439360000 beta1 20 3 4 [7, 6, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef1p7p6p4p1 (sumConsEq coef1p7p6p4p2 (sumConsEq coef1p7p6p4p3 (sumConsEq coef1p7p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef1p7p6p5 : classSum 620448401733239439360000 beta1 21 6 5 [7, 6, 5] = 0 := by
      have coef1p7p6p5p1 : classSum 620448401733239439360000 beta1 20 5 1 [7, 6, 5, 1] = 0 := by
        decide +kernel
      have coef1p7p6p5p2 : classSum 620448401733239439360000 beta1 20 4 2 [7, 6, 5, 2] = 0 := by
        decide +kernel
      have coef1p7p6p5p3 : classSum 620448401733239439360000 beta1 20 3 3 [7, 6, 5, 3] = 0 := by
        decide +kernel
      have coef1p7p6p5p4 : classSum 620448401733239439360000 beta1 20 2 4 [7, 6, 5, 4] = 0 := by
        decide +kernel
      have coef1p7p6p5p5 : classSum 620448401733239439360000 beta1 20 1 5 [7, 6, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 5 1 [7, 6, 5, 1], classSum 620448401733239439360000 beta1 20 4 2 [7, 6, 5, 2], classSum 620448401733239439360000 beta1 20 3 3 [7, 6, 5, 3], classSum 620448401733239439360000 beta1 20 2 4 [7, 6, 5, 4], classSum 620448401733239439360000 beta1 20 1 5 [7, 6, 5, 5]] : List ℤ).sum = 0
      refine (sumConsEq coef1p7p6p5p1 (sumConsEq coef1p7p6p5p2 (sumConsEq coef1p7p6p5p3 (sumConsEq coef1p7p6p5p4 (sumConsEq coef1p7p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef1p7p6p6 : classSum 620448401733239439360000 beta1 21 5 6 [7, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 10 1 [7, 6, 1], classSum 620448401733239439360000 beta1 21 9 2 [7, 6, 2], classSum 620448401733239439360000 beta1 21 8 3 [7, 6, 3], classSum 620448401733239439360000 beta1 21 7 4 [7, 6, 4], classSum 620448401733239439360000 beta1 21 6 5 [7, 6, 5], classSum 620448401733239439360000 beta1 21 5 6 [7, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef1p7p6p1 (sumConsEq coef1p7p6p2 (sumConsEq coef1p7p6p3 (sumConsEq coef1p7p6p4 (sumConsEq coef1p7p6p5 (sumConsEq coef1p7p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef1p7p7 : classSum 620448401733239439360000 beta1 22 10 7 [7, 7] = 0 := by
    have coef1p7p7p1 : classSum 620448401733239439360000 beta1 21 9 1 [7, 7, 1] = 0 := by
      decide +kernel
    have coef1p7p7p2 : classSum 620448401733239439360000 beta1 21 8 2 [7, 7, 2] = 0 := by
      decide +kernel
    have coef1p7p7p3 : classSum 620448401733239439360000 beta1 21 7 3 [7, 7, 3] = 0 := by
      decide +kernel
    have coef1p7p7p4 : classSum 620448401733239439360000 beta1 21 6 4 [7, 7, 4] = 0 := by
      have coef1p7p7p4p1 : classSum 620448401733239439360000 beta1 20 5 1 [7, 7, 4, 1] = 0 := by
        decide +kernel
      have coef1p7p7p4p2 : classSum 620448401733239439360000 beta1 20 4 2 [7, 7, 4, 2] = 0 := by
        decide +kernel
      have coef1p7p7p4p3 : classSum 620448401733239439360000 beta1 20 3 3 [7, 7, 4, 3] = 0 := by
        decide +kernel
      have coef1p7p7p4p4 : classSum 620448401733239439360000 beta1 20 2 4 [7, 7, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 5 1 [7, 7, 4, 1], classSum 620448401733239439360000 beta1 20 4 2 [7, 7, 4, 2], classSum 620448401733239439360000 beta1 20 3 3 [7, 7, 4, 3], classSum 620448401733239439360000 beta1 20 2 4 [7, 7, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef1p7p7p4p1 (sumConsEq coef1p7p7p4p2 (sumConsEq coef1p7p7p4p3 (sumConsEq coef1p7p7p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef1p7p7p5 : classSum 620448401733239439360000 beta1 21 5 5 [7, 7, 5] = 0 := by
      decide +kernel
    have coef1p7p7p6 : classSum 620448401733239439360000 beta1 21 4 6 [7, 7, 6] = 0 := by
      decide +kernel
    have coef1p7p7p7 : classSum 620448401733239439360000 beta1 21 3 7 [7, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 9 1 [7, 7, 1], classSum 620448401733239439360000 beta1 21 8 2 [7, 7, 2], classSum 620448401733239439360000 beta1 21 7 3 [7, 7, 3], classSum 620448401733239439360000 beta1 21 6 4 [7, 7, 4], classSum 620448401733239439360000 beta1 21 5 5 [7, 7, 5], classSum 620448401733239439360000 beta1 21 4 6 [7, 7, 6], classSum 620448401733239439360000 beta1 21 3 7 [7, 7, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef1p7p7p1 (sumConsEq coef1p7p7p2 (sumConsEq coef1p7p7p3 (sumConsEq coef1p7p7p4 (sumConsEq coef1p7p7p5 (sumConsEq coef1p7p7p6 (sumConsEq coef1p7p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  change ([classSum 620448401733239439360000 beta1 22 16 1 [7, 1], classSum 620448401733239439360000 beta1 22 15 2 [7, 2], classSum 620448401733239439360000 beta1 22 14 3 [7, 3], classSum 620448401733239439360000 beta1 22 13 4 [7, 4], classSum 620448401733239439360000 beta1 22 12 5 [7, 5], classSum 620448401733239439360000 beta1 22 11 6 [7, 6], classSum 620448401733239439360000 beta1 22 10 7 [7, 7]] : List ℤ).sum = 3200725881957187584000000
  refine (sumConsEq coef1p7p1 (sumConsEq coef1p7p2 (sumConsEq coef1p7p3 (sumConsEq coef1p7p4 (sumConsEq coef1p7p5 (sumConsEq coef1p7p6 (sumConsEq coef1p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p8 :
    classSum 620448401733239439360000 beta1 23 16 8 [8] = 1570510016887262330880000 := by
  have coef1p8p1 : classSum 620448401733239439360000 beta1 22 15 1 [8, 1] = 1499059411133072076288000 := by
    decide +kernel
  have coef1p8p2 : classSum 620448401733239439360000 beta1 22 14 2 [8, 2] = 66851500060272569241600 := by
    decide +kernel
  have coef1p8p3 : classSum 620448401733239439360000 beta1 22 13 3 [8, 3] = 119166626541742940160000 := by
    have coef1p8p3p1 : classSum 620448401733239439360000 beta1 21 12 1 [8, 3, 1] = 183558295240784335872000 := by
      decide +kernel
    have coef1p8p3p2 : classSum 620448401733239439360000 beta1 21 11 2 [8, 3, 2] = -120605442874594617139200 := by
      decide +kernel
    have coef1p8p3p3 : classSum 620448401733239439360000 beta1 21 10 3 [8, 3, 3] = 56213774175553221427200 := by
      have coef1p8p3p3p1 : classSum 620448401733239439360000 beta1 20 9 1 [8, 3, 3, 1] = -44327830738800133324800 := by
        decide +kernel
      have coef1p8p3p3p2 : classSum 620448401733239439360000 beta1 20 8 2 [8, 3, 3, 2] = 1154962784862222336000 := by
        decide +kernel
      have coef1p8p3p3p3 : classSum 620448401733239439360000 beta1 20 7 3 [8, 3, 3, 3] = 99386642129491132416000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 9 1 [8, 3, 3, 1], classSum 620448401733239439360000 beta1 20 8 2 [8, 3, 3, 2], classSum 620448401733239439360000 beta1 20 7 3 [8, 3, 3, 3]] : List ℤ).sum = 56213774175553221427200
      refine (sumConsEq coef1p8p3p3p1 (sumConsEq coef1p8p3p3p2 (sumConsEq coef1p8p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 12 1 [8, 3, 1], classSum 620448401733239439360000 beta1 21 11 2 [8, 3, 2], classSum 620448401733239439360000 beta1 21 10 3 [8, 3, 3]] : List ℤ).sum = 119166626541742940160000
    refine (sumConsEq coef1p8p3p1 (sumConsEq coef1p8p3p2 (sumConsEq coef1p8p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p8p4 : classSum 620448401733239439360000 beta1 22 12 4 [8, 4] = 50626866113649745920000 := by
    have coef1p8p4p1 : classSum 620448401733239439360000 beta1 21 11 1 [8, 4, 1] = -7337504504036612505600 := by
      decide +kernel
    have coef1p8p4p2 : classSum 620448401733239439360000 beta1 21 10 2 [8, 4, 2] = 36796037158346283417600 := by
      decide +kernel
    have coef1p8p4p3 : classSum 620448401733239439360000 beta1 21 9 3 [8, 4, 3] = -7915185371905523712000 := by
      have coef1p8p4p3p1 : classSum 620448401733239439360000 beta1 20 8 1 [8, 4, 3, 1] = -1236747714360238080000 := by
        decide +kernel
      have coef1p8p4p3p2 : classSum 620448401733239439360000 beta1 20 7 2 [8, 4, 3, 2] = -2369768201064456192000 := by
        decide +kernel
      have coef1p8p4p3p3 : classSum 620448401733239439360000 beta1 20 6 3 [8, 4, 3, 3] = -4308669456480829440000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 8 1 [8, 4, 3, 1], classSum 620448401733239439360000 beta1 20 7 2 [8, 4, 3, 2], classSum 620448401733239439360000 beta1 20 6 3 [8, 4, 3, 3]] : List ℤ).sum = -7915185371905523712000
      refine (sumConsEq coef1p8p4p3p1 (sumConsEq coef1p8p4p3p2 (sumConsEq coef1p8p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p8p4p4 : classSum 620448401733239439360000 beta1 21 8 4 [8, 4, 4] = 29083518831245598720000 := by
      have coef1p8p4p4p1 : classSum 620448401733239439360000 beta1 20 7 1 [8, 4, 4, 1] = 26390600420945080320000 := by
        decide +kernel
      have coef1p8p4p4p2 : classSum 620448401733239439360000 beta1 20 6 2 [8, 4, 4, 2] = 8078755230901555200000 := by
        decide +kernel
      have coef1p8p4p4p3 : classSum 620448401733239439360000 beta1 20 5 3 [8, 4, 4, 3] = -5385836820601036800000 := by
        decide +kernel
      have coef1p8p4p4p4 : classSum 620448401733239439360000 beta1 20 4 4 [8, 4, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 7 1 [8, 4, 4, 1], classSum 620448401733239439360000 beta1 20 6 2 [8, 4, 4, 2], classSum 620448401733239439360000 beta1 20 5 3 [8, 4, 4, 3], classSum 620448401733239439360000 beta1 20 4 4 [8, 4, 4, 4]] : List ℤ).sum = 29083518831245598720000
      refine (sumConsEq coef1p8p4p4p1 (sumConsEq coef1p8p4p4p2 (sumConsEq coef1p8p4p4p3 (sumConsEq coef1p8p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 11 1 [8, 4, 1], classSum 620448401733239439360000 beta1 21 10 2 [8, 4, 2], classSum 620448401733239439360000 beta1 21 9 3 [8, 4, 3], classSum 620448401733239439360000 beta1 21 8 4 [8, 4, 4]] : List ℤ).sum = 50626866113649745920000
    refine (sumConsEq coef1p8p4p1 (sumConsEq coef1p8p4p2 (sumConsEq coef1p8p4p3 (sumConsEq coef1p8p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p8p5 : classSum 620448401733239439360000 beta1 22 11 5 [8, 5] = -145805374407311268249600 := by
    have coef1p8p5p1 : classSum 620448401733239439360000 beta1 21 10 1 [8, 5, 1] = -153508317913397551104000 := by
      decide +kernel
    have coef1p8p5p2 : classSum 620448401733239439360000 beta1 21 9 2 [8, 5, 2] = 5663506630018690252800 := by
      decide +kernel
    have coef1p8p5p3 : classSum 620448401733239439360000 beta1 21 8 3 [8, 5, 3] = -4165047141264801792000 := by
      have coef1p8p5p3p1 : classSum 620448401733239439360000 beta1 20 7 1 [8, 5, 3, 1] = 1759373361396338688000 := by
        decide +kernel
      have coef1p8p5p3p2 : classSum 620448401733239439360000 beta1 20 6 2 [8, 5, 3, 2] = -4086054867895986585600 := by
        decide +kernel
      have coef1p8p5p3p3 : classSum 620448401733239439360000 beta1 20 5 3 [8, 5, 3, 3] = -1838365634765153894400 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 7 1 [8, 5, 3, 1], classSum 620448401733239439360000 beta1 20 6 2 [8, 5, 3, 2], classSum 620448401733239439360000 beta1 20 5 3 [8, 5, 3, 3]] : List ℤ).sum = -4165047141264801792000
      refine (sumConsEq coef1p8p5p3p1 (sumConsEq coef1p8p5p3p2 (sumConsEq coef1p8p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p8p5p4 : classSum 620448401733239439360000 beta1 21 7 4 [8, 5, 4] = 0 := by
      have coef1p8p5p4p1 : classSum 620448401733239439360000 beta1 20 6 1 [8, 5, 4, 1] = -1163340753249823948800 := by
        decide +kernel
      have coef1p8p5p4p2 : classSum 620448401733239439360000 beta1 20 5 2 [8, 5, 4, 2] = -129260083694424883200 := by
        decide +kernel
      have coef1p8p5p4p3 : classSum 620448401733239439360000 beta1 20 4 3 [8, 5, 4, 3] = 1292600836944248832000 := by
        decide +kernel
      have coef1p8p5p4p4 : classSum 620448401733239439360000 beta1 20 3 4 [8, 5, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 6 1 [8, 5, 4, 1], classSum 620448401733239439360000 beta1 20 5 2 [8, 5, 4, 2], classSum 620448401733239439360000 beta1 20 4 3 [8, 5, 4, 3], classSum 620448401733239439360000 beta1 20 3 4 [8, 5, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef1p8p5p4p1 (sumConsEq coef1p8p5p4p2 (sumConsEq coef1p8p5p4p3 (sumConsEq coef1p8p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef1p8p5p5 : classSum 620448401733239439360000 beta1 21 6 5 [8, 5, 5] = 6204484017332394393600 := by
      have coef1p8p5p5p1 : classSum 620448401733239439360000 beta1 20 5 1 [8, 5, 5, 1] = -1777326150798342144000 := by
        decide +kernel
      have coef1p8p5p5p2 : classSum 620448401733239439360000 beta1 20 4 2 [8, 5, 5, 2] = 5396608494242238873600 := by
        decide +kernel
      have coef1p8p5p5p3 : classSum 620448401733239439360000 beta1 20 3 3 [8, 5, 5, 3] = 2585201673888497664000 := by
        decide +kernel
      have coef1p8p5p5p4 : classSum 620448401733239439360000 beta1 20 2 4 [8, 5, 5, 4] = 0 := by
        decide +kernel
      have coef1p8p5p5p5 : classSum 620448401733239439360000 beta1 20 1 5 [8, 5, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 5 1 [8, 5, 5, 1], classSum 620448401733239439360000 beta1 20 4 2 [8, 5, 5, 2], classSum 620448401733239439360000 beta1 20 3 3 [8, 5, 5, 3], classSum 620448401733239439360000 beta1 20 2 4 [8, 5, 5, 4], classSum 620448401733239439360000 beta1 20 1 5 [8, 5, 5, 5]] : List ℤ).sum = 6204484017332394393600
      refine (sumConsEq coef1p8p5p5p1 (sumConsEq coef1p8p5p5p2 (sumConsEq coef1p8p5p5p3 (sumConsEq coef1p8p5p5p4 (sumConsEq coef1p8p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 10 1 [8, 5, 1], classSum 620448401733239439360000 beta1 21 9 2 [8, 5, 2], classSum 620448401733239439360000 beta1 21 8 3 [8, 5, 3], classSum 620448401733239439360000 beta1 21 7 4 [8, 5, 4], classSum 620448401733239439360000 beta1 21 6 5 [8, 5, 5]] : List ℤ).sum = -145805374407311268249600
    refine (sumConsEq coef1p8p5p1 (sumConsEq coef1p8p5p2 (sumConsEq coef1p8p5p3 (sumConsEq coef1p8p5p4 (sumConsEq coef1p8p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef1p8p6 : classSum 620448401733239439360000 beta1 22 10 6 [8, 6] = 0 := by
    have coef1p8p6p1 : classSum 620448401733239439360000 beta1 21 9 1 [8, 6, 1] = 0 := by
      decide +kernel
    have coef1p8p6p2 : classSum 620448401733239439360000 beta1 21 8 2 [8, 6, 2] = 0 := by
      decide +kernel
    have coef1p8p6p3 : classSum 620448401733239439360000 beta1 21 7 3 [8, 6, 3] = 0 := by
      decide +kernel
    have coef1p8p6p4 : classSum 620448401733239439360000 beta1 21 6 4 [8, 6, 4] = 0 := by
      have coef1p8p6p4p1 : classSum 620448401733239439360000 beta1 20 5 1 [8, 6, 4, 1] = 0 := by
        decide +kernel
      have coef1p8p6p4p2 : classSum 620448401733239439360000 beta1 20 4 2 [8, 6, 4, 2] = 0 := by
        decide +kernel
      have coef1p8p6p4p3 : classSum 620448401733239439360000 beta1 20 3 3 [8, 6, 4, 3] = 0 := by
        decide +kernel
      have coef1p8p6p4p4 : classSum 620448401733239439360000 beta1 20 2 4 [8, 6, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 5 1 [8, 6, 4, 1], classSum 620448401733239439360000 beta1 20 4 2 [8, 6, 4, 2], classSum 620448401733239439360000 beta1 20 3 3 [8, 6, 4, 3], classSum 620448401733239439360000 beta1 20 2 4 [8, 6, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef1p8p6p4p1 (sumConsEq coef1p8p6p4p2 (sumConsEq coef1p8p6p4p3 (sumConsEq coef1p8p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef1p8p6p5 : classSum 620448401733239439360000 beta1 21 5 5 [8, 6, 5] = 0 := by
      decide +kernel
    have coef1p8p6p6 : classSum 620448401733239439360000 beta1 21 4 6 [8, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 9 1 [8, 6, 1], classSum 620448401733239439360000 beta1 21 8 2 [8, 6, 2], classSum 620448401733239439360000 beta1 21 7 3 [8, 6, 3], classSum 620448401733239439360000 beta1 21 6 4 [8, 6, 4], classSum 620448401733239439360000 beta1 21 5 5 [8, 6, 5], classSum 620448401733239439360000 beta1 21 4 6 [8, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef1p8p6p1 (sumConsEq coef1p8p6p2 (sumConsEq coef1p8p6p3 (sumConsEq coef1p8p6p4 (sumConsEq coef1p8p6p5 (sumConsEq coef1p8p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef1p8p7 : classSum 620448401733239439360000 beta1 22 9 7 [8, 7] = 0 := by
    have coef1p8p7p1 : classSum 620448401733239439360000 beta1 21 8 1 [8, 7, 1] = 0 := by
      decide +kernel
    have coef1p8p7p2 : classSum 620448401733239439360000 beta1 21 7 2 [8, 7, 2] = 0 := by
      decide +kernel
    have coef1p8p7p3 : classSum 620448401733239439360000 beta1 21 6 3 [8, 7, 3] = 0 := by
      decide +kernel
    have coef1p8p7p4 : classSum 620448401733239439360000 beta1 21 5 4 [8, 7, 4] = 0 := by
      decide +kernel
    have coef1p8p7p5 : classSum 620448401733239439360000 beta1 21 4 5 [8, 7, 5] = 0 := by
      decide +kernel
    have coef1p8p7p6 : classSum 620448401733239439360000 beta1 21 3 6 [8, 7, 6] = 0 := by
      decide +kernel
    have coef1p8p7p7 : classSum 620448401733239439360000 beta1 21 2 7 [8, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 8 1 [8, 7, 1], classSum 620448401733239439360000 beta1 21 7 2 [8, 7, 2], classSum 620448401733239439360000 beta1 21 6 3 [8, 7, 3], classSum 620448401733239439360000 beta1 21 5 4 [8, 7, 4], classSum 620448401733239439360000 beta1 21 4 5 [8, 7, 5], classSum 620448401733239439360000 beta1 21 3 6 [8, 7, 6], classSum 620448401733239439360000 beta1 21 2 7 [8, 7, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef1p8p7p1 (sumConsEq coef1p8p7p2 (sumConsEq coef1p8p7p3 (sumConsEq coef1p8p7p4 (sumConsEq coef1p8p7p5 (sumConsEq coef1p8p7p6 (sumConsEq coef1p8p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef1p8p8 : classSum 620448401733239439360000 beta1 22 8 8 [8, 8] = -19389012554163732480000 := by
    have coef1p8p8p1 : classSum 620448401733239439360000 beta1 21 7 1 [8, 8, 1] = -7917180126283524096000 := by
      decide +kernel
    have coef1p8p8p2 : classSum 620448401733239439360000 beta1 21 6 2 [8, 8, 2] = -11902699373528291328000 := by
      decide +kernel
    have coef1p8p8p3 : classSum 620448401733239439360000 beta1 21 5 3 [8, 8, 3] = 430866945648082944000 := by
      decide +kernel
    have coef1p8p8p4 : classSum 620448401733239439360000 beta1 21 4 4 [8, 8, 4] = 0 := by
      decide +kernel
    have coef1p8p8p5 : classSum 620448401733239439360000 beta1 21 3 5 [8, 8, 5] = 0 := by
      decide +kernel
    have coef1p8p8p6 : classSum 620448401733239439360000 beta1 21 2 6 [8, 8, 6] = 0 := by
      decide +kernel
    have coef1p8p8p7 : classSum 620448401733239439360000 beta1 21 1 7 [8, 8, 7] = 0 := by
      decide +kernel
    have coef1p8p8p8 : classSum 620448401733239439360000 beta1 21 0 8 [8, 8, 8] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 7 1 [8, 8, 1], classSum 620448401733239439360000 beta1 21 6 2 [8, 8, 2], classSum 620448401733239439360000 beta1 21 5 3 [8, 8, 3], classSum 620448401733239439360000 beta1 21 4 4 [8, 8, 4], classSum 620448401733239439360000 beta1 21 3 5 [8, 8, 5], classSum 620448401733239439360000 beta1 21 2 6 [8, 8, 6], classSum 620448401733239439360000 beta1 21 1 7 [8, 8, 7], classSum 620448401733239439360000 beta1 21 0 8 [8, 8, 8]] : List ℤ).sum = -19389012554163732480000
    refine (sumConsEq coef1p8p8p1 (sumConsEq coef1p8p8p2 (sumConsEq coef1p8p8p3 (sumConsEq coef1p8p8p4 (sumConsEq coef1p8p8p5 (sumConsEq coef1p8p8p6 (sumConsEq coef1p8p8p7 (sumConsEq coef1p8p8p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
    decide
  change ([classSum 620448401733239439360000 beta1 22 15 1 [8, 1], classSum 620448401733239439360000 beta1 22 14 2 [8, 2], classSum 620448401733239439360000 beta1 22 13 3 [8, 3], classSum 620448401733239439360000 beta1 22 12 4 [8, 4], classSum 620448401733239439360000 beta1 22 11 5 [8, 5], classSum 620448401733239439360000 beta1 22 10 6 [8, 6], classSum 620448401733239439360000 beta1 22 9 7 [8, 7], classSum 620448401733239439360000 beta1 22 8 8 [8, 8]] : List ℤ).sum = 1570510016887262330880000
  refine (sumConsEq coef1p8p1 (sumConsEq coef1p8p2 (sumConsEq coef1p8p3 (sumConsEq coef1p8p4 (sumConsEq coef1p8p5 (sumConsEq coef1p8p6 (sumConsEq coef1p8p7 (sumConsEq coef1p8p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p9 :
    classSum 620448401733239439360000 beta1 23 15 9 [9] = 3446935565184663552000000 := by
  have coef1p9p1 : classSum 620448401733239439360000 beta1 22 14 1 [9, 1] = 3635285168091665088000000 := by
    decide +kernel
  have coef1p9p2 : classSum 620448401733239439360000 beta1 22 13 2 [9, 2] = -163643546172637859328000 := by
    decide +kernel
  have coef1p9p3 : classSum 620448401733239439360000 beta1 22 12 3 [9, 3] = -2162482613847908352000 := by
    have coef1p9p3p1 : classSum 620448401733239439360000 beta1 21 11 1 [9, 3, 1] = -168138374234450780160000 := by
      decide +kernel
    have coef1p9p3p2 : classSum 620448401733239439360000 beta1 21 10 2 [9, 3, 2] = 91275400898719285248000 := by
      decide +kernel
    have coef1p9p3p3 : classSum 620448401733239439360000 beta1 21 9 3 [9, 3, 3] = 74700490721883586560000 := by
      have coef1p9p3p3p1 : classSum 620448401733239439360000 beta1 20 8 1 [9, 3, 3, 1] = -4502023425819279360000 := by
        decide +kernel
      have coef1p9p3p3p2 : classSum 620448401733239439360000 beta1 20 7 2 [9, 3, 3, 2] = -2644474375406223360000 := by
        decide +kernel
      have coef1p9p3p3p3 : classSum 620448401733239439360000 beta1 20 6 3 [9, 3, 3, 3] = 81846988523109089280000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 8 1 [9, 3, 3, 1], classSum 620448401733239439360000 beta1 20 7 2 [9, 3, 3, 2], classSum 620448401733239439360000 beta1 20 6 3 [9, 3, 3, 3]] : List ℤ).sum = 74700490721883586560000
      refine (sumConsEq coef1p9p3p3p1 (sumConsEq coef1p9p3p3p2 (sumConsEq coef1p9p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 11 1 [9, 3, 1], classSum 620448401733239439360000 beta1 21 10 2 [9, 3, 2], classSum 620448401733239439360000 beta1 21 9 3 [9, 3, 3]] : List ℤ).sum = -2162482613847908352000
    refine (sumConsEq coef1p9p3p1 (sumConsEq coef1p9p3p2 (sumConsEq coef1p9p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p9p4 : classSum 620448401733239439360000 beta1 22 11 4 [9, 4] = -14664864257236537344000 := by
    have coef1p9p4p1 : classSum 620448401733239439360000 beta1 21 10 1 [9, 4, 1] = -24337665706919685120000 := by
      decide +kernel
    have coef1p9p4p2 : classSum 620448401733239439360000 beta1 21 9 2 [9, 4, 2] = 4210594032895810560000 := by
      decide +kernel
    have coef1p9p4p3 : classSum 620448401733239439360000 beta1 21 8 3 [9, 4, 3] = 12694616861594443776000 := by
      have coef1p9p4p3p1 : classSum 620448401733239439360000 beta1 20 7 1 [9, 4, 3, 1] = 636326646582122496000 := by
        decide +kernel
      have coef1p9p4p3p2 : classSum 620448401733239439360000 beta1 20 6 2 [9, 4, 3, 2] = 8866683210211706880000 := by
        decide +kernel
      have coef1p9p4p3p3 : classSum 620448401733239439360000 beta1 20 5 3 [9, 4, 3, 3] = 3191607004800614400000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 7 1 [9, 4, 3, 1], classSum 620448401733239439360000 beta1 20 6 2 [9, 4, 3, 2], classSum 620448401733239439360000 beta1 20 5 3 [9, 4, 3, 3]] : List ℤ).sum = 12694616861594443776000
      refine (sumConsEq coef1p9p4p3p1 (sumConsEq coef1p9p4p3p2 (sumConsEq coef1p9p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef1p9p4p4 : classSum 620448401733239439360000 beta1 21 7 4 [9, 4, 4] = -7232409444807106560000 := by
      have coef1p9p4p4p1 : classSum 620448401733239439360000 beta1 20 6 1 [9, 4, 4, 1] = -4856656980608649216000 := by
        decide +kernel
      have coef1p9p4p4p2 : classSum 620448401733239439360000 beta1 20 5 2 [9, 4, 4, 2] = -1597798256778307584000 := by
        decide +kernel
      have coef1p9p4p4p3 : classSum 620448401733239439360000 beta1 20 4 3 [9, 4, 4, 3] = -5625207345961082880000 := by
        decide +kernel
      have coef1p9p4p4p4 : classSum 620448401733239439360000 beta1 20 3 4 [9, 4, 4, 4] = 4847253138540933120000 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 6 1 [9, 4, 4, 1], classSum 620448401733239439360000 beta1 20 5 2 [9, 4, 4, 2], classSum 620448401733239439360000 beta1 20 4 3 [9, 4, 4, 3], classSum 620448401733239439360000 beta1 20 3 4 [9, 4, 4, 4]] : List ℤ).sum = -7232409444807106560000
      refine (sumConsEq coef1p9p4p4p1 (sumConsEq coef1p9p4p4p2 (sumConsEq coef1p9p4p4p3 (sumConsEq coef1p9p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 10 1 [9, 4, 1], classSum 620448401733239439360000 beta1 21 9 2 [9, 4, 2], classSum 620448401733239439360000 beta1 21 8 3 [9, 4, 3], classSum 620448401733239439360000 beta1 21 7 4 [9, 4, 4]] : List ℤ).sum = -14664864257236537344000
    refine (sumConsEq coef1p9p4p1 (sumConsEq coef1p9p4p2 (sumConsEq coef1p9p4p3 (sumConsEq coef1p9p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p9p5 : classSum 620448401733239439360000 beta1 22 10 5 [9, 5] = 1969677465819807744000 := by
    have coef1p9p5p1 : classSum 620448401733239439360000 beta1 21 9 1 [9, 5, 1] = -12502835476395264000000 := by
      decide +kernel
    have coef1p9p5p2 : classSum 620448401733239439360000 beta1 21 8 2 [9, 5, 2] = 7414502023027427328000 := by
      decide +kernel
    have coef1p9p5p3 : classSum 620448401733239439360000 beta1 21 7 3 [9, 5, 3] = 164139788818317312000 := by
      decide +kernel
    have coef1p9p5p4 : classSum 620448401733239439360000 beta1 21 6 4 [9, 5, 4] = 6893871130369327104000 := by
      have coef1p9p5p4p1 : classSum 620448401733239439360000 beta1 20 5 1 [9, 5, 4, 1] = 4667725244520898560000 := by
        decide +kernel
      have coef1p9p5p4p2 : classSum 620448401733239439360000 beta1 20 4 2 [9, 5, 4, 2] = 1077167364120207360000 := by
        decide +kernel
      have coef1p9p5p4p3 : classSum 620448401733239439360000 beta1 20 3 3 [9, 5, 4, 3] = 1148978521728221184000 := by
        decide +kernel
      have coef1p9p5p4p4 : classSum 620448401733239439360000 beta1 20 2 4 [9, 5, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 5 1 [9, 5, 4, 1], classSum 620448401733239439360000 beta1 20 4 2 [9, 5, 4, 2], classSum 620448401733239439360000 beta1 20 3 3 [9, 5, 4, 3], classSum 620448401733239439360000 beta1 20 2 4 [9, 5, 4, 4]] : List ℤ).sum = 6893871130369327104000
      refine (sumConsEq coef1p9p5p4p1 (sumConsEq coef1p9p5p4p2 (sumConsEq coef1p9p5p4p3 (sumConsEq coef1p9p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef1p9p5p5 : classSum 620448401733239439360000 beta1 21 5 5 [9, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 9 1 [9, 5, 1], classSum 620448401733239439360000 beta1 21 8 2 [9, 5, 2], classSum 620448401733239439360000 beta1 21 7 3 [9, 5, 3], classSum 620448401733239439360000 beta1 21 6 4 [9, 5, 4], classSum 620448401733239439360000 beta1 21 5 5 [9, 5, 5]] : List ℤ).sum = 1969677465819807744000
    refine (sumConsEq coef1p9p5p1 (sumConsEq coef1p9p5p2 (sumConsEq coef1p9p5p3 (sumConsEq coef1p9p5p4 (sumConsEq coef1p9p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef1p9p6 : classSum 620448401733239439360000 beta1 22 9 6 [9, 6] = 0 := by
    have coef1p9p6p1 : classSum 620448401733239439360000 beta1 21 8 1 [9, 6, 1] = 0 := by
      decide +kernel
    have coef1p9p6p2 : classSum 620448401733239439360000 beta1 21 7 2 [9, 6, 2] = 0 := by
      decide +kernel
    have coef1p9p6p3 : classSum 620448401733239439360000 beta1 21 6 3 [9, 6, 3] = 0 := by
      decide +kernel
    have coef1p9p6p4 : classSum 620448401733239439360000 beta1 21 5 4 [9, 6, 4] = 0 := by
      decide +kernel
    have coef1p9p6p5 : classSum 620448401733239439360000 beta1 21 4 5 [9, 6, 5] = 0 := by
      decide +kernel
    have coef1p9p6p6 : classSum 620448401733239439360000 beta1 21 3 6 [9, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 8 1 [9, 6, 1], classSum 620448401733239439360000 beta1 21 7 2 [9, 6, 2], classSum 620448401733239439360000 beta1 21 6 3 [9, 6, 3], classSum 620448401733239439360000 beta1 21 5 4 [9, 6, 4], classSum 620448401733239439360000 beta1 21 4 5 [9, 6, 5], classSum 620448401733239439360000 beta1 21 3 6 [9, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef1p9p6p1 (sumConsEq coef1p9p6p2 (sumConsEq coef1p9p6p3 (sumConsEq coef1p9p6p4 (sumConsEq coef1p9p6p5 (sumConsEq coef1p9p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef1p9p7 : classSum 620448401733239439360000 beta1 22 8 7 [9, 7] = -9848387329099038720000 := by
    have coef1p9p7p1 : classSum 620448401733239439360000 beta1 21 7 1 [9, 7, 1] = -2010712413024387072000 := by
      decide +kernel
    have coef1p9p7p2 : classSum 620448401733239439360000 beta1 21 6 2 [9, 7, 2] = -3624753669737840640000 := by
      decide +kernel
    have coef1p9p7p3 : classSum 620448401733239439360000 beta1 21 5 3 [9, 7, 3] = 218853051757756416000 := by
      decide +kernel
    have coef1p9p7p4 : classSum 620448401733239439360000 beta1 21 4 4 [9, 7, 4] = -2462096832274759680000 := by
      decide +kernel
    have coef1p9p7p5 : classSum 620448401733239439360000 beta1 21 3 5 [9, 7, 5] = -1969677465819807744000 := by
      decide +kernel
    have coef1p9p7p6 : classSum 620448401733239439360000 beta1 21 2 6 [9, 7, 6] = 0 := by
      decide +kernel
    have coef1p9p7p7 : classSum 620448401733239439360000 beta1 21 1 7 [9, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 7 1 [9, 7, 1], classSum 620448401733239439360000 beta1 21 6 2 [9, 7, 2], classSum 620448401733239439360000 beta1 21 5 3 [9, 7, 3], classSum 620448401733239439360000 beta1 21 4 4 [9, 7, 4], classSum 620448401733239439360000 beta1 21 3 5 [9, 7, 5], classSum 620448401733239439360000 beta1 21 2 6 [9, 7, 6], classSum 620448401733239439360000 beta1 21 1 7 [9, 7, 7]] : List ℤ).sum = -9848387329099038720000
    refine (sumConsEq coef1p9p7p1 (sumConsEq coef1p9p7p2 (sumConsEq coef1p9p7p3 (sumConsEq coef1p9p7p4 (sumConsEq coef1p9p7p5 (sumConsEq coef1p9p7p6 (sumConsEq coef1p9p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef1p9p8 : classSum 620448401733239439360000 beta1 22 7 8 [9, 8] = 0 := by
    have coef1p9p8p1 : classSum 620448401733239439360000 beta1 21 6 1 [9, 8, 1] = 4524102929304870912000 := by
      decide +kernel
    have coef1p9p8p2 : classSum 620448401733239439360000 beta1 21 5 2 [9, 8, 2] = -933545048904179712000 := by
      decide +kernel
    have coef1p9p8p3 : classSum 620448401733239439360000 beta1 21 4 3 [9, 8, 3] = -1436223152160276480000 := by
      decide +kernel
    have coef1p9p8p4 : classSum 620448401733239439360000 beta1 21 3 4 [9, 8, 4] = -2154334728240414720000 := by
      decide +kernel
    have coef1p9p8p5 : classSum 620448401733239439360000 beta1 21 2 5 [9, 8, 5] = 0 := by
      decide +kernel
    have coef1p9p8p6 : classSum 620448401733239439360000 beta1 21 1 6 [9, 8, 6] = 0 := by
      decide +kernel
    have coef1p9p8p7 : classSum 620448401733239439360000 beta1 21 0 7 [9, 8, 7] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 6 1 [9, 8, 1], classSum 620448401733239439360000 beta1 21 5 2 [9, 8, 2], classSum 620448401733239439360000 beta1 21 4 3 [9, 8, 3], classSum 620448401733239439360000 beta1 21 3 4 [9, 8, 4], classSum 620448401733239439360000 beta1 21 2 5 [9, 8, 5], classSum 620448401733239439360000 beta1 21 1 6 [9, 8, 6], classSum 620448401733239439360000 beta1 21 0 7 [9, 8, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef1p9p8p1 (sumConsEq coef1p9p8p2 (sumConsEq coef1p9p8p3 (sumConsEq coef1p9p8p4 (sumConsEq coef1p9p8p5 (sumConsEq coef1p9p8p6 (sumConsEq coef1p9p8p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef1p9p9 : classSum 620448401733239439360000 beta1 22 6 9 [9, 9] = 0 := by
    have coef1p9p9p1 : classSum 620448401733239439360000 beta1 21 5 1 [9, 9, 1] = -2659672504000512000000 := by
      decide +kernel
    have coef1p9p9p2 : classSum 620448401733239439360000 beta1 21 4 2 [9, 9, 2] = 957482101440184320000 := by
      decide +kernel
    have coef1p9p9p3 : classSum 620448401733239439360000 beta1 21 3 3 [9, 9, 3] = 1702190402560327680000 := by
      decide +kernel
    have coef1p9p9p4 : classSum 620448401733239439360000 beta1 21 2 4 [9, 9, 4] = 0 := by
      decide +kernel
    have coef1p9p9p5 : classSum 620448401733239439360000 beta1 21 1 5 [9, 9, 5] = 0 := by
      decide +kernel
    have coef1p9p9p6 : classSum 620448401733239439360000 beta1 21 0 6 [9, 9, 6] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 5 1 [9, 9, 1], classSum 620448401733239439360000 beta1 21 4 2 [9, 9, 2], classSum 620448401733239439360000 beta1 21 3 3 [9, 9, 3], classSum 620448401733239439360000 beta1 21 2 4 [9, 9, 4], classSum 620448401733239439360000 beta1 21 1 5 [9, 9, 5], classSum 620448401733239439360000 beta1 21 0 6 [9, 9, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef1p9p9p1 (sumConsEq coef1p9p9p2 (sumConsEq coef1p9p9p3 (sumConsEq coef1p9p9p4 (sumConsEq coef1p9p9p5 (sumConsEq coef1p9p9p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  change ([classSum 620448401733239439360000 beta1 22 14 1 [9, 1], classSum 620448401733239439360000 beta1 22 13 2 [9, 2], classSum 620448401733239439360000 beta1 22 12 3 [9, 3], classSum 620448401733239439360000 beta1 22 11 4 [9, 4], classSum 620448401733239439360000 beta1 22 10 5 [9, 5], classSum 620448401733239439360000 beta1 22 9 6 [9, 6], classSum 620448401733239439360000 beta1 22 8 7 [9, 7], classSum 620448401733239439360000 beta1 22 7 8 [9, 8], classSum 620448401733239439360000 beta1 22 6 9 [9, 9]] : List ℤ).sum = 3446935565184663552000000
  refine (sumConsEq coef1p9p1 (sumConsEq coef1p9p2 (sumConsEq coef1p9p3 (sumConsEq coef1p9p4 (sumConsEq coef1p9p5 (sumConsEq coef1p9p6 (sumConsEq coef1p9p7 (sumConsEq coef1p9p8 (sumConsEq coef1p9p9 (show ([] : List ℤ).sum = [].sum from rfl)))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p10 :
    classSum 620448401733239439360000 beta1 23 14 10 [10] = -434313881213267607552000 := by
  have coef1p10p1 : classSum 620448401733239439360000 beta1 22 13 1 [10, 1] = -619509246437647133568000 := by
    decide +kernel
  have coef1p10p2 : classSum 620448401733239439360000 beta1 22 12 2 [10, 2] = 147420644575204025625600 := by
    decide +kernel
  have coef1p10p3 : classSum 620448401733239439360000 beta1 22 11 3 [10, 3] = 14877220109020235366400 := by
    have coef1p10p3p1 : classSum 620448401733239439360000 beta1 21 10 1 [10, 3, 1] = 0 := by
      decide +kernel
    have coef1p10p3p2 : classSum 620448401733239439360000 beta1 21 9 2 [10, 3, 2] = 2985292409133146112000 := by
      decide +kernel
    have coef1p10p3p3 : classSum 620448401733239439360000 beta1 21 8 3 [10, 3, 3] = 11891927699887089254400 := by
      have coef1p10p3p3p1 : classSum 620448401733239439360000 beta1 20 7 1 [10, 3, 3, 1] = 0 := by
        decide +kernel
      have coef1p10p3p3p2 : classSum 620448401733239439360000 beta1 20 6 2 [10, 3, 3, 2] = 3619282343443896729600 := by
        decide +kernel
      have coef1p10p3p3p3 : classSum 620448401733239439360000 beta1 20 5 3 [10, 3, 3, 3] = 8272645356443192524800 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 7 1 [10, 3, 3, 1], classSum 620448401733239439360000 beta1 20 6 2 [10, 3, 3, 2], classSum 620448401733239439360000 beta1 20 5 3 [10, 3, 3, 3]] : List ℤ).sum = 11891927699887089254400
      refine (sumConsEq coef1p10p3p3p1 (sumConsEq coef1p10p3p3p2 (sumConsEq coef1p10p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 10 1 [10, 3, 1], classSum 620448401733239439360000 beta1 21 9 2 [10, 3, 2], classSum 620448401733239439360000 beta1 21 8 3 [10, 3, 3]] : List ℤ).sum = 14877220109020235366400
    refine (sumConsEq coef1p10p3p1 (sumConsEq coef1p10p3p2 (sumConsEq coef1p10p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p10p4 : classSum 620448401733239439360000 beta1 22 10 4 [10, 4] = 12556693844601274368000 := by
    have coef1p10p4p1 : classSum 620448401733239439360000 beta1 21 9 1 [10, 4, 1] = 16229642204936160000000 := by
      decide +kernel
    have coef1p10p4p2 : classSum 620448401733239439360000 beta1 21 8 2 [10, 4, 2] = -410670057570829056000 := by
      decide +kernel
    have coef1p10p4p3 : classSum 620448401733239439360000 beta1 21 7 3 [10, 4, 3] = -5847479976652554240000 := by
      decide +kernel
    have coef1p10p4p4 : classSum 620448401733239439360000 beta1 21 6 4 [10, 4, 4] = 2585201673888497664000 := by
      have coef1p10p4p4p1 : classSum 620448401733239439360000 beta1 20 5 1 [10, 4, 4, 1] = 1817719926952849920000 := by
        decide +kernel
      have coef1p10p4p4p2 : classSum 620448401733239439360000 beta1 20 4 2 [10, 4, 4, 2] = 121181328463523328000 := by
        decide +kernel
      have coef1p10p4p4p3 : classSum 620448401733239439360000 beta1 20 3 3 [10, 4, 4, 3] = 646300418472124416000 := by
        decide +kernel
      have coef1p10p4p4p4 : classSum 620448401733239439360000 beta1 20 2 4 [10, 4, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 620448401733239439360000 beta1 20 5 1 [10, 4, 4, 1], classSum 620448401733239439360000 beta1 20 4 2 [10, 4, 4, 2], classSum 620448401733239439360000 beta1 20 3 3 [10, 4, 4, 3], classSum 620448401733239439360000 beta1 20 2 4 [10, 4, 4, 4]] : List ℤ).sum = 2585201673888497664000
      refine (sumConsEq coef1p10p4p4p1 (sumConsEq coef1p10p4p4p2 (sumConsEq coef1p10p4p4p3 (sumConsEq coef1p10p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 620448401733239439360000 beta1 21 9 1 [10, 4, 1], classSum 620448401733239439360000 beta1 21 8 2 [10, 4, 2], classSum 620448401733239439360000 beta1 21 7 3 [10, 4, 3], classSum 620448401733239439360000 beta1 21 6 4 [10, 4, 4]] : List ℤ).sum = 12556693844601274368000
    refine (sumConsEq coef1p10p4p1 (sumConsEq coef1p10p4p2 (sumConsEq coef1p10p4p3 (sumConsEq coef1p10p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p10p5 : classSum 620448401733239439360000 beta1 22 9 5 [10, 5] = 0 := by
    have coef1p10p5p1 : classSum 620448401733239439360000 beta1 21 8 1 [10, 5, 1] = -2954516198729711616000 := by
      decide +kernel
    have coef1p10p5p2 : classSum 620448401733239439360000 beta1 21 7 2 [10, 5, 2] = 196967746581980774400 := by
      decide +kernel
    have coef1p10p5p3 : classSum 620448401733239439360000 beta1 21 6 3 [10, 5, 3] = 2757548452147730841600 := by
      decide +kernel
    have coef1p10p5p4 : classSum 620448401733239439360000 beta1 21 5 4 [10, 5, 4] = 0 := by
      decide +kernel
    have coef1p10p5p5 : classSum 620448401733239439360000 beta1 21 4 5 [10, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 8 1 [10, 5, 1], classSum 620448401733239439360000 beta1 21 7 2 [10, 5, 2], classSum 620448401733239439360000 beta1 21 6 3 [10, 5, 3], classSum 620448401733239439360000 beta1 21 5 4 [10, 5, 4], classSum 620448401733239439360000 beta1 21 4 5 [10, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef1p10p5p1 (sumConsEq coef1p10p5p2 (sumConsEq coef1p10p5p3 (sumConsEq coef1p10p5p4 (sumConsEq coef1p10p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef1p10p6 : classSum 620448401733239439360000 beta1 22 8 6 [10, 6] = 10340806695553990656000 := by
    have coef1p10p6p1 : classSum 620448401733239439360000 beta1 21 7 1 [10, 6, 1] = 3166872050513409638400 := by
      decide +kernel
    have coef1p10p6p2 : classSum 620448401733239439360000 beta1 21 6 2 [10, 6, 2] = 3123785355948601344000 := by
      decide +kernel
    have coef1p10p6p3 : classSum 620448401733239439360000 beta1 21 5 3 [10, 6, 3] = 2757548452147730841600 := by
      decide +kernel
    have coef1p10p6p4 : classSum 620448401733239439360000 beta1 21 4 4 [10, 6, 4] = 1292600836944248832000 := by
      decide +kernel
    have coef1p10p6p5 : classSum 620448401733239439360000 beta1 21 3 5 [10, 6, 5] = 0 := by
      decide +kernel
    have coef1p10p6p6 : classSum 620448401733239439360000 beta1 21 2 6 [10, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 7 1 [10, 6, 1], classSum 620448401733239439360000 beta1 21 6 2 [10, 6, 2], classSum 620448401733239439360000 beta1 21 5 3 [10, 6, 3], classSum 620448401733239439360000 beta1 21 4 4 [10, 6, 4], classSum 620448401733239439360000 beta1 21 3 5 [10, 6, 5], classSum 620448401733239439360000 beta1 21 2 6 [10, 6, 6]] : List ℤ).sum = 10340806695553990656000
    refine (sumConsEq coef1p10p6p1 (sumConsEq coef1p10p6p2 (sumConsEq coef1p10p6p3 (sumConsEq coef1p10p6p4 (sumConsEq coef1p10p6p5 (sumConsEq coef1p10p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef1p10p7 : classSum 620448401733239439360000 beta1 22 7 7 [10, 7] = 0 := by
    have coef1p10p7p1 : classSum 620448401733239439360000 beta1 21 6 1 [10, 7, 1] = 4653363012999295795200 := by
      decide +kernel
    have coef1p10p7p2 : classSum 620448401733239439360000 beta1 21 5 2 [10, 7, 2] = -960217764587156275200 := by
      decide +kernel
    have coef1p10p7p3 : classSum 620448401733239439360000 beta1 21 4 3 [10, 7, 3] = -1477258099364855808000 := by
      decide +kernel
    have coef1p10p7p4 : classSum 620448401733239439360000 beta1 21 3 4 [10, 7, 4] = -2215887149047283712000 := by
      decide +kernel
    have coef1p10p7p5 : classSum 620448401733239439360000 beta1 21 2 5 [10, 7, 5] = 0 := by
      decide +kernel
    have coef1p10p7p6 : classSum 620448401733239439360000 beta1 21 1 6 [10, 7, 6] = 0 := by
      decide +kernel
    have coef1p10p7p7 : classSum 620448401733239439360000 beta1 21 0 7 [10, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 6 1 [10, 7, 1], classSum 620448401733239439360000 beta1 21 5 2 [10, 7, 2], classSum 620448401733239439360000 beta1 21 4 3 [10, 7, 3], classSum 620448401733239439360000 beta1 21 3 4 [10, 7, 4], classSum 620448401733239439360000 beta1 21 2 5 [10, 7, 5], classSum 620448401733239439360000 beta1 21 1 6 [10, 7, 6], classSum 620448401733239439360000 beta1 21 0 7 [10, 7, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef1p10p7p1 (sumConsEq coef1p10p7p2 (sumConsEq coef1p10p7p3 (sumConsEq coef1p10p7p4 (sumConsEq coef1p10p7p5 (sumConsEq coef1p10p7p6 (sumConsEq coef1p10p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef1p10p8 : classSum 620448401733239439360000 beta1 22 6 8 [10, 8] = 0 := by
    have coef1p10p8p1 : classSum 620448401733239439360000 beta1 21 5 1 [10, 8, 1] = -1346459205150259200000 := by
      decide +kernel
    have coef1p10p8p2 : classSum 620448401733239439360000 beta1 21 4 2 [10, 8, 2] = 484725313854093312000 := by
      decide +kernel
    have coef1p10p8p3 : classSum 620448401733239439360000 beta1 21 3 3 [10, 8, 3] = 861733891296165888000 := by
      decide +kernel
    have coef1p10p8p4 : classSum 620448401733239439360000 beta1 21 2 4 [10, 8, 4] = 0 := by
      decide +kernel
    have coef1p10p8p5 : classSum 620448401733239439360000 beta1 21 1 5 [10, 8, 5] = 0 := by
      decide +kernel
    have coef1p10p8p6 : classSum 620448401733239439360000 beta1 21 0 6 [10, 8, 6] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 5 1 [10, 8, 1], classSum 620448401733239439360000 beta1 21 4 2 [10, 8, 2], classSum 620448401733239439360000 beta1 21 3 3 [10, 8, 3], classSum 620448401733239439360000 beta1 21 2 4 [10, 8, 4], classSum 620448401733239439360000 beta1 21 1 5 [10, 8, 5], classSum 620448401733239439360000 beta1 21 0 6 [10, 8, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef1p10p8p1 (sumConsEq coef1p10p8p2 (sumConsEq coef1p10p8p3 (sumConsEq coef1p10p8p4 (sumConsEq coef1p10p8p5 (sumConsEq coef1p10p8p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef1p10p9 : classSum 620448401733239439360000 beta1 22 5 9 [10, 9] = 0 := by
    decide +kernel
  have coef1p10p10 : classSum 620448401733239439360000 beta1 22 4 10 [10, 10] = 0 := by
    decide +kernel
  change ([classSum 620448401733239439360000 beta1 22 13 1 [10, 1], classSum 620448401733239439360000 beta1 22 12 2 [10, 2], classSum 620448401733239439360000 beta1 22 11 3 [10, 3], classSum 620448401733239439360000 beta1 22 10 4 [10, 4], classSum 620448401733239439360000 beta1 22 9 5 [10, 5], classSum 620448401733239439360000 beta1 22 8 6 [10, 6], classSum 620448401733239439360000 beta1 22 7 7 [10, 7], classSum 620448401733239439360000 beta1 22 6 8 [10, 8], classSum 620448401733239439360000 beta1 22 5 9 [10, 9], classSum 620448401733239439360000 beta1 22 4 10 [10, 10]] : List ℤ).sum = -434313881213267607552000
  refine (sumConsEq coef1p10p1 (sumConsEq coef1p10p2 (sumConsEq coef1p10p3 (sumConsEq coef1p10p4 (sumConsEq coef1p10p5 (sumConsEq coef1p10p6 (sumConsEq coef1p10p7 (sumConsEq coef1p10p8 (sumConsEq coef1p10p9 (sumConsEq coef1p10p10 (show ([] : List ℤ).sum = [].sum from rfl))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p11 :
    classSum 620448401733239439360000 beta1 23 13 11 [11] = 0 := by
  have coef1p11p1 : classSum 620448401733239439360000 beta1 22 12 1 [11, 1] = 0 := by
    decide +kernel
  have coef1p11p2 : classSum 620448401733239439360000 beta1 22 11 2 [11, 2] = 0 := by
    decide +kernel
  have coef1p11p3 : classSum 620448401733239439360000 beta1 22 10 3 [11, 3] = 0 := by
    have coef1p11p3p1 : classSum 620448401733239439360000 beta1 21 9 1 [11, 3, 1] = 0 := by
      decide +kernel
    have coef1p11p3p2 : classSum 620448401733239439360000 beta1 21 8 2 [11, 3, 2] = 0 := by
      decide +kernel
    have coef1p11p3p3 : classSum 620448401733239439360000 beta1 21 7 3 [11, 3, 3] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 9 1 [11, 3, 1], classSum 620448401733239439360000 beta1 21 8 2 [11, 3, 2], classSum 620448401733239439360000 beta1 21 7 3 [11, 3, 3]] : List ℤ).sum = 0
    refine (sumConsEq coef1p11p3p1 (sumConsEq coef1p11p3p2 (sumConsEq coef1p11p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p11p4 : classSum 620448401733239439360000 beta1 22 9 4 [11, 4] = 0 := by
    have coef1p11p4p1 : classSum 620448401733239439360000 beta1 21 8 1 [11, 4, 1] = 0 := by
      decide +kernel
    have coef1p11p4p2 : classSum 620448401733239439360000 beta1 21 7 2 [11, 4, 2] = 0 := by
      decide +kernel
    have coef1p11p4p3 : classSum 620448401733239439360000 beta1 21 6 3 [11, 4, 3] = 0 := by
      decide +kernel
    have coef1p11p4p4 : classSum 620448401733239439360000 beta1 21 5 4 [11, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 8 1 [11, 4, 1], classSum 620448401733239439360000 beta1 21 7 2 [11, 4, 2], classSum 620448401733239439360000 beta1 21 6 3 [11, 4, 3], classSum 620448401733239439360000 beta1 21 5 4 [11, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef1p11p4p1 (sumConsEq coef1p11p4p2 (sumConsEq coef1p11p4p3 (sumConsEq coef1p11p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p11p5 : classSum 620448401733239439360000 beta1 22 8 5 [11, 5] = 0 := by
    have coef1p11p5p1 : classSum 620448401733239439360000 beta1 21 7 1 [11, 5, 1] = 0 := by
      decide +kernel
    have coef1p11p5p2 : classSum 620448401733239439360000 beta1 21 6 2 [11, 5, 2] = 0 := by
      decide +kernel
    have coef1p11p5p3 : classSum 620448401733239439360000 beta1 21 5 3 [11, 5, 3] = 0 := by
      decide +kernel
    have coef1p11p5p4 : classSum 620448401733239439360000 beta1 21 4 4 [11, 5, 4] = 0 := by
      decide +kernel
    have coef1p11p5p5 : classSum 620448401733239439360000 beta1 21 3 5 [11, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 7 1 [11, 5, 1], classSum 620448401733239439360000 beta1 21 6 2 [11, 5, 2], classSum 620448401733239439360000 beta1 21 5 3 [11, 5, 3], classSum 620448401733239439360000 beta1 21 4 4 [11, 5, 4], classSum 620448401733239439360000 beta1 21 3 5 [11, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef1p11p5p1 (sumConsEq coef1p11p5p2 (sumConsEq coef1p11p5p3 (sumConsEq coef1p11p5p4 (sumConsEq coef1p11p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef1p11p6 : classSum 620448401733239439360000 beta1 22 7 6 [11, 6] = 0 := by
    have coef1p11p6p1 : classSum 620448401733239439360000 beta1 21 6 1 [11, 6, 1] = 0 := by
      decide +kernel
    have coef1p11p6p2 : classSum 620448401733239439360000 beta1 21 5 2 [11, 6, 2] = 0 := by
      decide +kernel
    have coef1p11p6p3 : classSum 620448401733239439360000 beta1 21 4 3 [11, 6, 3] = 0 := by
      decide +kernel
    have coef1p11p6p4 : classSum 620448401733239439360000 beta1 21 3 4 [11, 6, 4] = 0 := by
      decide +kernel
    have coef1p11p6p5 : classSum 620448401733239439360000 beta1 21 2 5 [11, 6, 5] = 0 := by
      decide +kernel
    have coef1p11p6p6 : classSum 620448401733239439360000 beta1 21 1 6 [11, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 6 1 [11, 6, 1], classSum 620448401733239439360000 beta1 21 5 2 [11, 6, 2], classSum 620448401733239439360000 beta1 21 4 3 [11, 6, 3], classSum 620448401733239439360000 beta1 21 3 4 [11, 6, 4], classSum 620448401733239439360000 beta1 21 2 5 [11, 6, 5], classSum 620448401733239439360000 beta1 21 1 6 [11, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef1p11p6p1 (sumConsEq coef1p11p6p2 (sumConsEq coef1p11p6p3 (sumConsEq coef1p11p6p4 (sumConsEq coef1p11p6p5 (sumConsEq coef1p11p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef1p11p7 : classSum 620448401733239439360000 beta1 22 6 7 [11, 7] = 0 := by
    have coef1p11p7p1 : classSum 620448401733239439360000 beta1 21 5 1 [11, 7, 1] = 0 := by
      decide +kernel
    have coef1p11p7p2 : classSum 620448401733239439360000 beta1 21 4 2 [11, 7, 2] = 0 := by
      decide +kernel
    have coef1p11p7p3 : classSum 620448401733239439360000 beta1 21 3 3 [11, 7, 3] = 0 := by
      decide +kernel
    have coef1p11p7p4 : classSum 620448401733239439360000 beta1 21 2 4 [11, 7, 4] = 0 := by
      decide +kernel
    have coef1p11p7p5 : classSum 620448401733239439360000 beta1 21 1 5 [11, 7, 5] = 0 := by
      decide +kernel
    have coef1p11p7p6 : classSum 620448401733239439360000 beta1 21 0 6 [11, 7, 6] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 5 1 [11, 7, 1], classSum 620448401733239439360000 beta1 21 4 2 [11, 7, 2], classSum 620448401733239439360000 beta1 21 3 3 [11, 7, 3], classSum 620448401733239439360000 beta1 21 2 4 [11, 7, 4], classSum 620448401733239439360000 beta1 21 1 5 [11, 7, 5], classSum 620448401733239439360000 beta1 21 0 6 [11, 7, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef1p11p7p1 (sumConsEq coef1p11p7p2 (sumConsEq coef1p11p7p3 (sumConsEq coef1p11p7p4 (sumConsEq coef1p11p7p5 (sumConsEq coef1p11p7p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef1p11p8 : classSum 620448401733239439360000 beta1 22 5 8 [11, 8] = 0 := by
    decide +kernel
  have coef1p11p9 : classSum 620448401733239439360000 beta1 22 4 9 [11, 9] = 0 := by
    decide +kernel
  have coef1p11p10 : classSum 620448401733239439360000 beta1 22 3 10 [11, 10] = 0 := by
    decide +kernel
  have coef1p11p11 : classSum 620448401733239439360000 beta1 22 2 11 [11, 11] = 0 := by
    decide +kernel
  change ([classSum 620448401733239439360000 beta1 22 12 1 [11, 1], classSum 620448401733239439360000 beta1 22 11 2 [11, 2], classSum 620448401733239439360000 beta1 22 10 3 [11, 3], classSum 620448401733239439360000 beta1 22 9 4 [11, 4], classSum 620448401733239439360000 beta1 22 8 5 [11, 5], classSum 620448401733239439360000 beta1 22 7 6 [11, 6], classSum 620448401733239439360000 beta1 22 6 7 [11, 7], classSum 620448401733239439360000 beta1 22 5 8 [11, 8], classSum 620448401733239439360000 beta1 22 4 9 [11, 9], classSum 620448401733239439360000 beta1 22 3 10 [11, 10], classSum 620448401733239439360000 beta1 22 2 11 [11, 11]] : List ℤ).sum = 0
  refine (sumConsEq coef1p11p1 (sumConsEq coef1p11p2 (sumConsEq coef1p11p3 (sumConsEq coef1p11p4 (sumConsEq coef1p11p5 (sumConsEq coef1p11p6 (sumConsEq coef1p11p7 (sumConsEq coef1p11p8 (sumConsEq coef1p11p9 (sumConsEq coef1p11p10 (sumConsEq coef1p11p11 (show ([] : List ℤ).sum = [].sum from rfl)))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p12 :
    classSum 620448401733239439360000 beta1 23 12 12 [12] = 0 := by
  have coef1p12p1 : classSum 620448401733239439360000 beta1 22 11 1 [12, 1] = 0 := by
    decide +kernel
  have coef1p12p2 : classSum 620448401733239439360000 beta1 22 10 2 [12, 2] = 0 := by
    decide +kernel
  have coef1p12p3 : classSum 620448401733239439360000 beta1 22 9 3 [12, 3] = 0 := by
    have coef1p12p3p1 : classSum 620448401733239439360000 beta1 21 8 1 [12, 3, 1] = 0 := by
      decide +kernel
    have coef1p12p3p2 : classSum 620448401733239439360000 beta1 21 7 2 [12, 3, 2] = 0 := by
      decide +kernel
    have coef1p12p3p3 : classSum 620448401733239439360000 beta1 21 6 3 [12, 3, 3] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 8 1 [12, 3, 1], classSum 620448401733239439360000 beta1 21 7 2 [12, 3, 2], classSum 620448401733239439360000 beta1 21 6 3 [12, 3, 3]] : List ℤ).sum = 0
    refine (sumConsEq coef1p12p3p1 (sumConsEq coef1p12p3p2 (sumConsEq coef1p12p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p12p4 : classSum 620448401733239439360000 beta1 22 8 4 [12, 4] = 0 := by
    have coef1p12p4p1 : classSum 620448401733239439360000 beta1 21 7 1 [12, 4, 1] = 0 := by
      decide +kernel
    have coef1p12p4p2 : classSum 620448401733239439360000 beta1 21 6 2 [12, 4, 2] = 0 := by
      decide +kernel
    have coef1p12p4p3 : classSum 620448401733239439360000 beta1 21 5 3 [12, 4, 3] = 0 := by
      decide +kernel
    have coef1p12p4p4 : classSum 620448401733239439360000 beta1 21 4 4 [12, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 7 1 [12, 4, 1], classSum 620448401733239439360000 beta1 21 6 2 [12, 4, 2], classSum 620448401733239439360000 beta1 21 5 3 [12, 4, 3], classSum 620448401733239439360000 beta1 21 4 4 [12, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef1p12p4p1 (sumConsEq coef1p12p4p2 (sumConsEq coef1p12p4p3 (sumConsEq coef1p12p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p12p5 : classSum 620448401733239439360000 beta1 22 7 5 [12, 5] = 0 := by
    have coef1p12p5p1 : classSum 620448401733239439360000 beta1 21 6 1 [12, 5, 1] = 0 := by
      decide +kernel
    have coef1p12p5p2 : classSum 620448401733239439360000 beta1 21 5 2 [12, 5, 2] = 0 := by
      decide +kernel
    have coef1p12p5p3 : classSum 620448401733239439360000 beta1 21 4 3 [12, 5, 3] = 0 := by
      decide +kernel
    have coef1p12p5p4 : classSum 620448401733239439360000 beta1 21 3 4 [12, 5, 4] = 0 := by
      decide +kernel
    have coef1p12p5p5 : classSum 620448401733239439360000 beta1 21 2 5 [12, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 6 1 [12, 5, 1], classSum 620448401733239439360000 beta1 21 5 2 [12, 5, 2], classSum 620448401733239439360000 beta1 21 4 3 [12, 5, 3], classSum 620448401733239439360000 beta1 21 3 4 [12, 5, 4], classSum 620448401733239439360000 beta1 21 2 5 [12, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef1p12p5p1 (sumConsEq coef1p12p5p2 (sumConsEq coef1p12p5p3 (sumConsEq coef1p12p5p4 (sumConsEq coef1p12p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef1p12p6 : classSum 620448401733239439360000 beta1 22 6 6 [12, 6] = 0 := by
    have coef1p12p6p1 : classSum 620448401733239439360000 beta1 21 5 1 [12, 6, 1] = 0 := by
      decide +kernel
    have coef1p12p6p2 : classSum 620448401733239439360000 beta1 21 4 2 [12, 6, 2] = 0 := by
      decide +kernel
    have coef1p12p6p3 : classSum 620448401733239439360000 beta1 21 3 3 [12, 6, 3] = 0 := by
      decide +kernel
    have coef1p12p6p4 : classSum 620448401733239439360000 beta1 21 2 4 [12, 6, 4] = 0 := by
      decide +kernel
    have coef1p12p6p5 : classSum 620448401733239439360000 beta1 21 1 5 [12, 6, 5] = 0 := by
      decide +kernel
    have coef1p12p6p6 : classSum 620448401733239439360000 beta1 21 0 6 [12, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 5 1 [12, 6, 1], classSum 620448401733239439360000 beta1 21 4 2 [12, 6, 2], classSum 620448401733239439360000 beta1 21 3 3 [12, 6, 3], classSum 620448401733239439360000 beta1 21 2 4 [12, 6, 4], classSum 620448401733239439360000 beta1 21 1 5 [12, 6, 5], classSum 620448401733239439360000 beta1 21 0 6 [12, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef1p12p6p1 (sumConsEq coef1p12p6p2 (sumConsEq coef1p12p6p3 (sumConsEq coef1p12p6p4 (sumConsEq coef1p12p6p5 (sumConsEq coef1p12p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef1p12p7 : classSum 620448401733239439360000 beta1 22 5 7 [12, 7] = 0 := by
    decide +kernel
  have coef1p12p8 : classSum 620448401733239439360000 beta1 22 4 8 [12, 8] = 0 := by
    decide +kernel
  have coef1p12p9 : classSum 620448401733239439360000 beta1 22 3 9 [12, 9] = 0 := by
    decide +kernel
  have coef1p12p10 : classSum 620448401733239439360000 beta1 22 2 10 [12, 10] = 0 := by
    decide +kernel
  have coef1p12p11 : classSum 620448401733239439360000 beta1 22 1 11 [12, 11] = 0 := by
    decide +kernel
  have coef1p12p12 : classSum 620448401733239439360000 beta1 22 0 12 [12, 12] = 0 := by
    decide +kernel
  change ([classSum 620448401733239439360000 beta1 22 11 1 [12, 1], classSum 620448401733239439360000 beta1 22 10 2 [12, 2], classSum 620448401733239439360000 beta1 22 9 3 [12, 3], classSum 620448401733239439360000 beta1 22 8 4 [12, 4], classSum 620448401733239439360000 beta1 22 7 5 [12, 5], classSum 620448401733239439360000 beta1 22 6 6 [12, 6], classSum 620448401733239439360000 beta1 22 5 7 [12, 7], classSum 620448401733239439360000 beta1 22 4 8 [12, 8], classSum 620448401733239439360000 beta1 22 3 9 [12, 9], classSum 620448401733239439360000 beta1 22 2 10 [12, 10], classSum 620448401733239439360000 beta1 22 1 11 [12, 11], classSum 620448401733239439360000 beta1 22 0 12 [12, 12]] : List ℤ).sum = 0
  refine (sumConsEq coef1p12p1 (sumConsEq coef1p12p2 (sumConsEq coef1p12p3 (sumConsEq coef1p12p4 (sumConsEq coef1p12p5 (sumConsEq coef1p12p6 (sumConsEq coef1p12p7 (sumConsEq coef1p12p8 (sumConsEq coef1p12p9 (sumConsEq coef1p12p10 (sumConsEq coef1p12p11 (sumConsEq coef1p12p12 (show ([] : List ℤ).sum = [].sum from rfl))))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p13 :
    classSum 620448401733239439360000 beta1 23 11 13 [13] = 0 := by
  have coef1p13p1 : classSum 620448401733239439360000 beta1 22 10 1 [13, 1] = 0 := by
    decide +kernel
  have coef1p13p2 : classSum 620448401733239439360000 beta1 22 9 2 [13, 2] = 0 := by
    decide +kernel
  have coef1p13p3 : classSum 620448401733239439360000 beta1 22 8 3 [13, 3] = 0 := by
    have coef1p13p3p1 : classSum 620448401733239439360000 beta1 21 7 1 [13, 3, 1] = 0 := by
      decide +kernel
    have coef1p13p3p2 : classSum 620448401733239439360000 beta1 21 6 2 [13, 3, 2] = 0 := by
      decide +kernel
    have coef1p13p3p3 : classSum 620448401733239439360000 beta1 21 5 3 [13, 3, 3] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 7 1 [13, 3, 1], classSum 620448401733239439360000 beta1 21 6 2 [13, 3, 2], classSum 620448401733239439360000 beta1 21 5 3 [13, 3, 3]] : List ℤ).sum = 0
    refine (sumConsEq coef1p13p3p1 (sumConsEq coef1p13p3p2 (sumConsEq coef1p13p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef1p13p4 : classSum 620448401733239439360000 beta1 22 7 4 [13, 4] = 0 := by
    have coef1p13p4p1 : classSum 620448401733239439360000 beta1 21 6 1 [13, 4, 1] = 0 := by
      decide +kernel
    have coef1p13p4p2 : classSum 620448401733239439360000 beta1 21 5 2 [13, 4, 2] = 0 := by
      decide +kernel
    have coef1p13p4p3 : classSum 620448401733239439360000 beta1 21 4 3 [13, 4, 3] = 0 := by
      decide +kernel
    have coef1p13p4p4 : classSum 620448401733239439360000 beta1 21 3 4 [13, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 6 1 [13, 4, 1], classSum 620448401733239439360000 beta1 21 5 2 [13, 4, 2], classSum 620448401733239439360000 beta1 21 4 3 [13, 4, 3], classSum 620448401733239439360000 beta1 21 3 4 [13, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef1p13p4p1 (sumConsEq coef1p13p4p2 (sumConsEq coef1p13p4p3 (sumConsEq coef1p13p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p13p5 : classSum 620448401733239439360000 beta1 22 6 5 [13, 5] = 0 := by
    have coef1p13p5p1 : classSum 620448401733239439360000 beta1 21 5 1 [13, 5, 1] = 0 := by
      decide +kernel
    have coef1p13p5p2 : classSum 620448401733239439360000 beta1 21 4 2 [13, 5, 2] = 0 := by
      decide +kernel
    have coef1p13p5p3 : classSum 620448401733239439360000 beta1 21 3 3 [13, 5, 3] = 0 := by
      decide +kernel
    have coef1p13p5p4 : classSum 620448401733239439360000 beta1 21 2 4 [13, 5, 4] = 0 := by
      decide +kernel
    have coef1p13p5p5 : classSum 620448401733239439360000 beta1 21 1 5 [13, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 5 1 [13, 5, 1], classSum 620448401733239439360000 beta1 21 4 2 [13, 5, 2], classSum 620448401733239439360000 beta1 21 3 3 [13, 5, 3], classSum 620448401733239439360000 beta1 21 2 4 [13, 5, 4], classSum 620448401733239439360000 beta1 21 1 5 [13, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef1p13p5p1 (sumConsEq coef1p13p5p2 (sumConsEq coef1p13p5p3 (sumConsEq coef1p13p5p4 (sumConsEq coef1p13p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef1p13p6 : classSum 620448401733239439360000 beta1 22 5 6 [13, 6] = 0 := by
    decide +kernel
  have coef1p13p7 : classSum 620448401733239439360000 beta1 22 4 7 [13, 7] = 0 := by
    decide +kernel
  have coef1p13p8 : classSum 620448401733239439360000 beta1 22 3 8 [13, 8] = 0 := by
    decide +kernel
  have coef1p13p9 : classSum 620448401733239439360000 beta1 22 2 9 [13, 9] = 0 := by
    decide +kernel
  have coef1p13p10 : classSum 620448401733239439360000 beta1 22 1 10 [13, 10] = 0 := by
    decide +kernel
  have coef1p13p11 : classSum 620448401733239439360000 beta1 22 0 11 [13, 11] = 0 := by
    decide +kernel
  change ([classSum 620448401733239439360000 beta1 22 10 1 [13, 1], classSum 620448401733239439360000 beta1 22 9 2 [13, 2], classSum 620448401733239439360000 beta1 22 8 3 [13, 3], classSum 620448401733239439360000 beta1 22 7 4 [13, 4], classSum 620448401733239439360000 beta1 22 6 5 [13, 5], classSum 620448401733239439360000 beta1 22 5 6 [13, 6], classSum 620448401733239439360000 beta1 22 4 7 [13, 7], classSum 620448401733239439360000 beta1 22 3 8 [13, 8], classSum 620448401733239439360000 beta1 22 2 9 [13, 9], classSum 620448401733239439360000 beta1 22 1 10 [13, 10], classSum 620448401733239439360000 beta1 22 0 11 [13, 11]] : List ℤ).sum = 0
  refine (sumConsEq coef1p13p1 (sumConsEq coef1p13p2 (sumConsEq coef1p13p3 (sumConsEq coef1p13p4 (sumConsEq coef1p13p5 (sumConsEq coef1p13p6 (sumConsEq coef1p13p7 (sumConsEq coef1p13p8 (sumConsEq coef1p13p9 (sumConsEq coef1p13p10 (sumConsEq coef1p13p11 (show ([] : List ℤ).sum = [].sum from rfl)))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p14 :
    classSum 620448401733239439360000 beta1 23 10 14 [14] = 0 := by
  have coef1p14p1 : classSum 620448401733239439360000 beta1 22 9 1 [14, 1] = 0 := by
    decide +kernel
  have coef1p14p2 : classSum 620448401733239439360000 beta1 22 8 2 [14, 2] = 0 := by
    decide +kernel
  have coef1p14p3 : classSum 620448401733239439360000 beta1 22 7 3 [14, 3] = 0 := by
    decide +kernel
  have coef1p14p4 : classSum 620448401733239439360000 beta1 22 6 4 [14, 4] = 0 := by
    have coef1p14p4p1 : classSum 620448401733239439360000 beta1 21 5 1 [14, 4, 1] = 0 := by
      decide +kernel
    have coef1p14p4p2 : classSum 620448401733239439360000 beta1 21 4 2 [14, 4, 2] = 0 := by
      decide +kernel
    have coef1p14p4p3 : classSum 620448401733239439360000 beta1 21 3 3 [14, 4, 3] = 0 := by
      decide +kernel
    have coef1p14p4p4 : classSum 620448401733239439360000 beta1 21 2 4 [14, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 620448401733239439360000 beta1 21 5 1 [14, 4, 1], classSum 620448401733239439360000 beta1 21 4 2 [14, 4, 2], classSum 620448401733239439360000 beta1 21 3 3 [14, 4, 3], classSum 620448401733239439360000 beta1 21 2 4 [14, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef1p14p4p1 (sumConsEq coef1p14p4p2 (sumConsEq coef1p14p4p3 (sumConsEq coef1p14p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef1p14p5 : classSum 620448401733239439360000 beta1 22 5 5 [14, 5] = 0 := by
    decide +kernel
  have coef1p14p6 : classSum 620448401733239439360000 beta1 22 4 6 [14, 6] = 0 := by
    decide +kernel
  have coef1p14p7 : classSum 620448401733239439360000 beta1 22 3 7 [14, 7] = 0 := by
    decide +kernel
  have coef1p14p8 : classSum 620448401733239439360000 beta1 22 2 8 [14, 8] = 0 := by
    decide +kernel
  have coef1p14p9 : classSum 620448401733239439360000 beta1 22 1 9 [14, 9] = 0 := by
    decide +kernel
  have coef1p14p10 : classSum 620448401733239439360000 beta1 22 0 10 [14, 10] = 0 := by
    decide +kernel
  change ([classSum 620448401733239439360000 beta1 22 9 1 [14, 1], classSum 620448401733239439360000 beta1 22 8 2 [14, 2], classSum 620448401733239439360000 beta1 22 7 3 [14, 3], classSum 620448401733239439360000 beta1 22 6 4 [14, 4], classSum 620448401733239439360000 beta1 22 5 5 [14, 5], classSum 620448401733239439360000 beta1 22 4 6 [14, 6], classSum 620448401733239439360000 beta1 22 3 7 [14, 7], classSum 620448401733239439360000 beta1 22 2 8 [14, 8], classSum 620448401733239439360000 beta1 22 1 9 [14, 9], classSum 620448401733239439360000 beta1 22 0 10 [14, 10]] : List ℤ).sum = 0
  refine (sumConsEq coef1p14p1 (sumConsEq coef1p14p2 (sumConsEq coef1p14p3 (sumConsEq coef1p14p4 (sumConsEq coef1p14p5 (sumConsEq coef1p14p6 (sumConsEq coef1p14p7 (sumConsEq coef1p14p8 (sumConsEq coef1p14p9 (sumConsEq coef1p14p10 (show ([] : List ℤ).sum = [].sum from rfl))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p15 :
    classSum 620448401733239439360000 beta1 23 9 15 [15] = 0 := by
  have coef1p15p1 : classSum 620448401733239439360000 beta1 22 8 1 [15, 1] = 0 := by
    decide +kernel
  have coef1p15p2 : classSum 620448401733239439360000 beta1 22 7 2 [15, 2] = 0 := by
    decide +kernel
  have coef1p15p3 : classSum 620448401733239439360000 beta1 22 6 3 [15, 3] = 0 := by
    decide +kernel
  have coef1p15p4 : classSum 620448401733239439360000 beta1 22 5 4 [15, 4] = 0 := by
    decide +kernel
  have coef1p15p5 : classSum 620448401733239439360000 beta1 22 4 5 [15, 5] = 0 := by
    decide +kernel
  have coef1p15p6 : classSum 620448401733239439360000 beta1 22 3 6 [15, 6] = 0 := by
    decide +kernel
  have coef1p15p7 : classSum 620448401733239439360000 beta1 22 2 7 [15, 7] = 0 := by
    decide +kernel
  have coef1p15p8 : classSum 620448401733239439360000 beta1 22 1 8 [15, 8] = 0 := by
    decide +kernel
  have coef1p15p9 : classSum 620448401733239439360000 beta1 22 0 9 [15, 9] = 0 := by
    decide +kernel
  change ([classSum 620448401733239439360000 beta1 22 8 1 [15, 1], classSum 620448401733239439360000 beta1 22 7 2 [15, 2], classSum 620448401733239439360000 beta1 22 6 3 [15, 3], classSum 620448401733239439360000 beta1 22 5 4 [15, 4], classSum 620448401733239439360000 beta1 22 4 5 [15, 5], classSum 620448401733239439360000 beta1 22 3 6 [15, 6], classSum 620448401733239439360000 beta1 22 2 7 [15, 7], classSum 620448401733239439360000 beta1 22 1 8 [15, 8], classSum 620448401733239439360000 beta1 22 0 9 [15, 9]] : List ℤ).sum = 0
  refine (sumConsEq coef1p15p1 (sumConsEq coef1p15p2 (sumConsEq coef1p15p3 (sumConsEq coef1p15p4 (sumConsEq coef1p15p5 (sumConsEq coef1p15p6 (sumConsEq coef1p15p7 (sumConsEq coef1p15p8 (sumConsEq coef1p15p9 (show ([] : List ℤ).sum = [].sum from rfl)))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p16 :
    classSum 620448401733239439360000 beta1 23 8 16 [16] = 0 := by
  have coef1p16p1 : classSum 620448401733239439360000 beta1 22 7 1 [16, 1] = 0 := by
    decide +kernel
  have coef1p16p2 : classSum 620448401733239439360000 beta1 22 6 2 [16, 2] = 0 := by
    decide +kernel
  have coef1p16p3 : classSum 620448401733239439360000 beta1 22 5 3 [16, 3] = 0 := by
    decide +kernel
  have coef1p16p4 : classSum 620448401733239439360000 beta1 22 4 4 [16, 4] = 0 := by
    decide +kernel
  have coef1p16p5 : classSum 620448401733239439360000 beta1 22 3 5 [16, 5] = 0 := by
    decide +kernel
  have coef1p16p6 : classSum 620448401733239439360000 beta1 22 2 6 [16, 6] = 0 := by
    decide +kernel
  have coef1p16p7 : classSum 620448401733239439360000 beta1 22 1 7 [16, 7] = 0 := by
    decide +kernel
  have coef1p16p8 : classSum 620448401733239439360000 beta1 22 0 8 [16, 8] = 0 := by
    decide +kernel
  change ([classSum 620448401733239439360000 beta1 22 7 1 [16, 1], classSum 620448401733239439360000 beta1 22 6 2 [16, 2], classSum 620448401733239439360000 beta1 22 5 3 [16, 3], classSum 620448401733239439360000 beta1 22 4 4 [16, 4], classSum 620448401733239439360000 beta1 22 3 5 [16, 5], classSum 620448401733239439360000 beta1 22 2 6 [16, 6], classSum 620448401733239439360000 beta1 22 1 7 [16, 7], classSum 620448401733239439360000 beta1 22 0 8 [16, 8]] : List ℤ).sum = 0
  refine (sumConsEq coef1p16p1 (sumConsEq coef1p16p2 (sumConsEq coef1p16p3 (sumConsEq coef1p16p4 (sumConsEq coef1p16p5 (sumConsEq coef1p16p6 (sumConsEq coef1p16p7 (sumConsEq coef1p16p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p17 :
    classSum 620448401733239439360000 beta1 23 7 17 [17] = 0 := by
  have coef1p17p1 : classSum 620448401733239439360000 beta1 22 6 1 [17, 1] = 0 := by
    decide +kernel
  have coef1p17p2 : classSum 620448401733239439360000 beta1 22 5 2 [17, 2] = 0 := by
    decide +kernel
  have coef1p17p3 : classSum 620448401733239439360000 beta1 22 4 3 [17, 3] = 0 := by
    decide +kernel
  have coef1p17p4 : classSum 620448401733239439360000 beta1 22 3 4 [17, 4] = 0 := by
    decide +kernel
  have coef1p17p5 : classSum 620448401733239439360000 beta1 22 2 5 [17, 5] = 0 := by
    decide +kernel
  have coef1p17p6 : classSum 620448401733239439360000 beta1 22 1 6 [17, 6] = 0 := by
    decide +kernel
  have coef1p17p7 : classSum 620448401733239439360000 beta1 22 0 7 [17, 7] = 0 := by
    decide +kernel
  change ([classSum 620448401733239439360000 beta1 22 6 1 [17, 1], classSum 620448401733239439360000 beta1 22 5 2 [17, 2], classSum 620448401733239439360000 beta1 22 4 3 [17, 3], classSum 620448401733239439360000 beta1 22 3 4 [17, 4], classSum 620448401733239439360000 beta1 22 2 5 [17, 5], classSum 620448401733239439360000 beta1 22 1 6 [17, 6], classSum 620448401733239439360000 beta1 22 0 7 [17, 7]] : List ℤ).sum = 0
  refine (sumConsEq coef1p17p1 (sumConsEq coef1p17p2 (sumConsEq coef1p17p3 (sumConsEq coef1p17p4 (sumConsEq coef1p17p5 (sumConsEq coef1p17p6 (sumConsEq coef1p17p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p18 :
    classSum 620448401733239439360000 beta1 23 6 18 [18] = 0 := by
  have coef1p18p1 : classSum 620448401733239439360000 beta1 22 5 1 [18, 1] = 0 := by
    decide +kernel
  have coef1p18p2 : classSum 620448401733239439360000 beta1 22 4 2 [18, 2] = 0 := by
    decide +kernel
  have coef1p18p3 : classSum 620448401733239439360000 beta1 22 3 3 [18, 3] = 0 := by
    decide +kernel
  have coef1p18p4 : classSum 620448401733239439360000 beta1 22 2 4 [18, 4] = 0 := by
    decide +kernel
  have coef1p18p5 : classSum 620448401733239439360000 beta1 22 1 5 [18, 5] = 0 := by
    decide +kernel
  have coef1p18p6 : classSum 620448401733239439360000 beta1 22 0 6 [18, 6] = 0 := by
    decide +kernel
  change ([classSum 620448401733239439360000 beta1 22 5 1 [18, 1], classSum 620448401733239439360000 beta1 22 4 2 [18, 2], classSum 620448401733239439360000 beta1 22 3 3 [18, 3], classSum 620448401733239439360000 beta1 22 2 4 [18, 4], classSum 620448401733239439360000 beta1 22 1 5 [18, 5], classSum 620448401733239439360000 beta1 22 0 6 [18, 6]] : List ℤ).sum = 0
  refine (sumConsEq coef1p18p1 (sumConsEq coef1p18p2 (sumConsEq coef1p18p3 (sumConsEq coef1p18p4 (sumConsEq coef1p18p5 (sumConsEq coef1p18p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p19 :
    classSum 620448401733239439360000 beta1 23 5 19 [19] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p20 :
    classSum 620448401733239439360000 beta1 23 4 20 [20] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p21 :
    classSum 620448401733239439360000 beta1 23 3 21 [21] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p22 :
    classSum 620448401733239439360000 beta1 23 2 22 [22] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p23 :
    classSum 620448401733239439360000 beta1 23 1 23 [23] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1p24 :
    classSum 620448401733239439360000 beta1 23 0 24 [24] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef1 :
    classSum 620448401733239439360000 beta1 24 24 24 [] = 620448401733239439360000 := by
  change ([classSum 620448401733239439360000 beta1 23 23 1 [1], classSum 620448401733239439360000 beta1 23 22 2 [2], classSum 620448401733239439360000 beta1 23 21 3 [3], classSum 620448401733239439360000 beta1 23 20 4 [4], classSum 620448401733239439360000 beta1 23 19 5 [5], classSum 620448401733239439360000 beta1 23 18 6 [6], classSum 620448401733239439360000 beta1 23 17 7 [7], classSum 620448401733239439360000 beta1 23 16 8 [8], classSum 620448401733239439360000 beta1 23 15 9 [9], classSum 620448401733239439360000 beta1 23 14 10 [10], classSum 620448401733239439360000 beta1 23 13 11 [11], classSum 620448401733239439360000 beta1 23 12 12 [12], classSum 620448401733239439360000 beta1 23 11 13 [13], classSum 620448401733239439360000 beta1 23 10 14 [14], classSum 620448401733239439360000 beta1 23 9 15 [15], classSum 620448401733239439360000 beta1 23 8 16 [16], classSum 620448401733239439360000 beta1 23 7 17 [17], classSum 620448401733239439360000 beta1 23 6 18 [18], classSum 620448401733239439360000 beta1 23 5 19 [19], classSum 620448401733239439360000 beta1 23 4 20 [20], classSum 620448401733239439360000 beta1 23 3 21 [21], classSum 620448401733239439360000 beta1 23 2 22 [22], classSum 620448401733239439360000 beta1 23 1 23 [23], classSum 620448401733239439360000 beta1 23 0 24 [24]] : List ℤ).sum = 620448401733239439360000
  refine (sumConsEq coef1p1 (sumConsEq coef1p2 (sumConsEq coef1p3 (sumConsEq coef1p4 (sumConsEq coef1p5 (sumConsEq coef1p6 (sumConsEq coef1p7 (sumConsEq coef1p8 (sumConsEq coef1p9 (sumConsEq coef1p10 (sumConsEq coef1p11 (sumConsEq coef1p12 (sumConsEq coef1p13 (sumConsEq coef1p14 (sumConsEq coef1p15 (sumConsEq coef1p16 (sumConsEq coef1p17 (sumConsEq coef1p18 (sumConsEq coef1p19 (sumConsEq coef1p20 (sumConsEq coef1p21 (sumConsEq coef1p22 (sumConsEq coef1p23 (sumConsEq coef1p24 (show ([] : List ℤ).sum = [].sum from rfl))))))))))))))))))))))))).trans ?_
  decide

private theorem shift1 : shiftedCoefficient 4 3 parts 1 = 1 := by
  change (↑(classSum 620448401733239439360000 beta1 24 24 24 []) : ℚ) / 620448401733239439360000 = 1
  rw [coef1]
  norm_num

private def beta2 : List (List ℕ) := [[11, 10, 7, 6], [11, 10, 9, 4], [19, 6, 5, 4]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p1 :
    classSum 304888344611713860501504000000 beta2 27 27 1 [1] = 93256954174230721598355231600000 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p2 :
    classSum 304888344611713860501504000000 beta2 27 26 2 [2] = -75267916588782019694787661065600 := by
  have coef2p2p1 : classSum 304888344611713860501504000000 beta2 26 25 1 [2, 1] = -192857918836504349427891091200000 := by
    decide +kernel
  have coef2p2p2 : classSum 304888344611713860501504000000 beta2 26 24 2 [2, 2] = 117590002247722329733103430134400 := by
    have coef2p2p2p1 : classSum 304888344611713860501504000000 beta2 25 23 1 [2, 2, 1] = 190565816585617368040459794480000 := by
      decide +kernel
    have coef2p2p2p2 : classSum 304888344611713860501504000000 beta2 25 22 2 [2, 2, 2] = -72975814337895038307356364345600 := by
      have coef2p2p2p2p1 : classSum 304888344611713860501504000000 beta2 24 21 1 [2, 2, 2, 1] = -106524611944829907726050228275200 := by
        decide +kernel
      have coef2p2p2p2p2 : classSum 304888344611713860501504000000 beta2 24 20 2 [2, 2, 2, 2] = 33548797606934869418693863929600 := by
        have coef2p2p2p2p2p1 : classSum 304888344611713860501504000000 beta2 23 19 1 [2, 2, 2, 2, 1] = 36780972035552959383304184649600 := by
          decide +kernel
        have coef2p2p2p2p2p2 : classSum 304888344611713860501504000000 beta2 23 18 2 [2, 2, 2, 2, 2] = -3232174428618089964610320720000 := by
          have coef2p2p2p2p2p2p1 : classSum 304888344611713860501504000000 beta2 22 17 1 [2, 2, 2, 2, 2, 1] = -8811820256051297514315686400000 := by
            decide +kernel
          have coef2p2p2p2p2p2p2 : classSum 304888344611713860501504000000 beta2 22 16 2 [2, 2, 2, 2, 2, 2] = 5579645827433207549705365680000 := by
            have coef2p2p2p2p2p2p2p1 : classSum 304888344611713860501504000000 beta2 21 15 1 [2, 2, 2, 2, 2, 2, 1] = 1555802264689090558559218800000 := by
              decide +kernel
            have coef2p2p2p2p2p2p2p2 : classSum 304888344611713860501504000000 beta2 21 14 2 [2, 2, 2, 2, 2, 2, 2] = 4023843562744116991146146880000 := by
              decide +kernel
            change ([classSum 304888344611713860501504000000 beta2 21 15 1 [2, 2, 2, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 21 14 2 [2, 2, 2, 2, 2, 2, 2]] : List ℤ).sum = 5579645827433207549705365680000
            refine (sumConsEq coef2p2p2p2p2p2p2p1 (sumConsEq coef2p2p2p2p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
            decide
          change ([classSum 304888344611713860501504000000 beta2 22 17 1 [2, 2, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 22 16 2 [2, 2, 2, 2, 2, 2]] : List ℤ).sum = -3232174428618089964610320720000
          refine (sumConsEq coef2p2p2p2p2p2p1 (sumConsEq coef2p2p2p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 19 1 [2, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 23 18 2 [2, 2, 2, 2, 2]] : List ℤ).sum = 33548797606934869418693863929600
        refine (sumConsEq coef2p2p2p2p2p1 (sumConsEq coef2p2p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 21 1 [2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 24 20 2 [2, 2, 2, 2]] : List ℤ).sum = -72975814337895038307356364345600
      refine (sumConsEq coef2p2p2p2p1 (sumConsEq coef2p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 23 1 [2, 2, 1], classSum 304888344611713860501504000000 beta2 25 22 2 [2, 2, 2]] : List ℤ).sum = 117590002247722329733103430134400
    refine (sumConsEq coef2p2p2p1 (sumConsEq coef2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 25 1 [2, 1], classSum 304888344611713860501504000000 beta2 26 24 2 [2, 2]] : List ℤ).sum = -75267916588782019694787661065600
  refine (sumConsEq coef2p2p1 (sumConsEq coef2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p3 :
    classSum 304888344611713860501504000000 beta2 27 25 3 [3] = 13850002397588326908942805401600 := by
  have coef2p3p1 : classSum 304888344611713860501504000000 beta2 26 24 1 [3, 1] = 15000394029715652840117035200000 := by
    decide +kernel
  have coef2p3p2 : classSum 304888344611713860501504000000 beta2 26 23 2 [3, 2] = -3337863774752399152849222233600 := by
    have coef2p3p2p1 : classSum 304888344611713860501504000000 beta2 25 22 1 [3, 2, 1] = -3103985439262081836945939456000 := by
      decide +kernel
    have coef2p3p2p2 : classSum 304888344611713860501504000000 beta2 25 21 2 [3, 2, 2] = -233878335490317315903282777600 := by
      have coef2p3p2p2p1 : classSum 304888344611713860501504000000 beta2 24 20 1 [3, 2, 2, 1] = -399035348701482941174856729600 := by
        decide +kernel
      have coef2p3p2p2p2 : classSum 304888344611713860501504000000 beta2 24 19 2 [3, 2, 2, 2] = 165157013211165625271573952000 := by
        have coef2p3p2p2p2p1 : classSum 304888344611713860501504000000 beta2 23 18 1 [3, 2, 2, 2, 1] = -147482419890743014581504000000 := by
          decide +kernel
        have coef2p3p2p2p2p2 : classSum 304888344611713860501504000000 beta2 23 17 2 [3, 2, 2, 2, 2] = 312639433101908639853077952000 := by
          have coef2p3p2p2p2p2p1 : classSum 304888344611713860501504000000 beta2 22 16 1 [3, 2, 2, 2, 2, 1] = 139486216653509642100055872000 := by
            decide +kernel
          have coef2p3p2p2p2p2p2 : classSum 304888344611713860501504000000 beta2 22 15 2 [3, 2, 2, 2, 2, 2] = 173153216448398997753022080000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 16 1 [3, 2, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 22 15 2 [3, 2, 2, 2, 2, 2]] : List ℤ).sum = 312639433101908639853077952000
          refine (sumConsEq coef2p3p2p2p2p2p1 (sumConsEq coef2p3p2p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 18 1 [3, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 23 17 2 [3, 2, 2, 2, 2]] : List ℤ).sum = 165157013211165625271573952000
        refine (sumConsEq coef2p3p2p2p2p1 (sumConsEq coef2p3p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 20 1 [3, 2, 2, 1], classSum 304888344611713860501504000000 beta2 24 19 2 [3, 2, 2, 2]] : List ℤ).sum = -233878335490317315903282777600
      refine (sumConsEq coef2p3p2p2p1 (sumConsEq coef2p3p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 22 1 [3, 2, 1], classSum 304888344611713860501504000000 beta2 25 21 2 [3, 2, 2]] : List ℤ).sum = -3337863774752399152849222233600
    refine (sumConsEq coef2p3p2p1 (sumConsEq coef2p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef2p3p3 : classSum 304888344611713860501504000000 beta2 26 22 3 [3, 3] = 2187472142625073221674992435200 := by
    have coef2p3p3p1 : classSum 304888344611713860501504000000 beta2 25 21 1 [3, 3, 1] = 4493836942401256446186359769600 := by
      decide +kernel
    have coef2p3p3p2 : classSum 304888344611713860501504000000 beta2 25 20 2 [3, 3, 2] = -2047709770172337082082093222400 := by
      have coef2p3p3p2p1 : classSum 304888344611713860501504000000 beta2 24 19 1 [3, 3, 2, 1] = -1991731260740279150634083942400 := by
        decide +kernel
      have coef2p3p3p2p2 : classSum 304888344611713860501504000000 beta2 24 18 2 [3, 3, 2, 2] = -55978509432057931448009280000 := by
        have coef2p3p3p2p2p1 : classSum 304888344611713860501504000000 beta2 23 17 1 [3, 3, 2, 2, 1] = 142906523812802817542354880000 := by
          decide +kernel
        have coef2p3p3p2p2p2 : classSum 304888344611713860501504000000 beta2 23 16 2 [3, 3, 2, 2, 2] = -198885033244860748990364160000 := by
          have coef2p3p3p2p2p2p1 : classSum 304888344611713860501504000000 beta2 22 15 1 [3, 3, 2, 2, 2, 1] = -17028591942499855874956800000 := by
            decide +kernel
          have coef2p3p3p2p2p2p2 : classSum 304888344611713860501504000000 beta2 22 14 2 [3, 3, 2, 2, 2, 2] = -181856441302360893115407360000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 15 1 [3, 3, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 22 14 2 [3, 3, 2, 2, 2, 2]] : List ℤ).sum = -198885033244860748990364160000
          refine (sumConsEq coef2p3p3p2p2p2p1 (sumConsEq coef2p3p3p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 17 1 [3, 3, 2, 2, 1], classSum 304888344611713860501504000000 beta2 23 16 2 [3, 3, 2, 2, 2]] : List ℤ).sum = -55978509432057931448009280000
        refine (sumConsEq coef2p3p3p2p2p1 (sumConsEq coef2p3p3p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 19 1 [3, 3, 2, 1], classSum 304888344611713860501504000000 beta2 24 18 2 [3, 3, 2, 2]] : List ℤ).sum = -2047709770172337082082093222400
      refine (sumConsEq coef2p3p3p2p1 (sumConsEq coef2p3p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef2p3p3p3 : classSum 304888344611713860501504000000 beta2 25 19 3 [3, 3, 3] = -258655029603846142429274112000 := by
      have coef2p3p3p3p1 : classSum 304888344611713860501504000000 beta2 24 18 1 [3, 3, 3, 1] = -1563624283130701422478848000 := by
        decide +kernel
      have coef2p3p3p3p2 : classSum 304888344611713860501504000000 beta2 24 17 2 [3, 3, 3, 2] = -116530759502109851616926208000 := by
        have coef2p3p3p3p2p1 : classSum 304888344611713860501504000000 beta2 23 16 1 [3, 3, 3, 2, 1] = -161243091263614178531801088000 := by
          decide +kernel
        have coef2p3p3p3p2p2 : classSum 304888344611713860501504000000 beta2 23 15 2 [3, 3, 3, 2, 2] = 44712331761504326914874880000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 16 1 [3, 3, 3, 2, 1], classSum 304888344611713860501504000000 beta2 23 15 2 [3, 3, 3, 2, 2]] : List ℤ).sum = -116530759502109851616926208000
        refine (sumConsEq coef2p3p3p3p2p1 (sumConsEq coef2p3p3p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      have coef2p3p3p3p3 : classSum 304888344611713860501504000000 beta2 24 16 3 [3, 3, 3, 3] = -140560645818605589389869056000 := by
        have coef2p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 23 15 1 [3, 3, 3, 3, 1] = 383494392782111004389259264000 := by
          decide +kernel
        have coef2p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 23 14 2 [3, 3, 3, 3, 2] = -57260904309531733619128320000 := by
          decide +kernel
        have coef2p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 23 13 3 [3, 3, 3, 3, 3] = -466794134291184860160000000000 := by
          have coef2p3p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 12 1 [3, 3, 3, 3, 3, 1] = -29441867932211934431232000000 := by
            decide +kernel
          have coef2p3p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 11 2 [3, 3, 3, 3, 3, 2] = -21394051099924755732480000000 := by
            decide +kernel
          have coef2p3p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 10 3 [3, 3, 3, 3, 3, 3] = -415958215259048169996288000000 := by
            have coef2p3p3p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 21 9 1 [3, 3, 3, 3, 3, 3, 1] = 15922544354109689167872000000 := by
              decide +kernel
            have coef2p3p3p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 21 8 2 [3, 3, 3, 3, 3, 3, 2] = 2198786721357276610560000000 := by
              decide +kernel
            have coef2p3p3p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 21 7 3 [3, 3, 3, 3, 3, 3, 3] = -434079546334515135774720000000 := by
              decide +kernel
            change ([classSum 304888344611713860501504000000 beta2 21 9 1 [3, 3, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 21 8 2 [3, 3, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 21 7 3 [3, 3, 3, 3, 3, 3, 3]] : List ℤ).sum = -415958215259048169996288000000
            refine (sumConsEq coef2p3p3p3p3p3p3p1 (sumConsEq coef2p3p3p3p3p3p3p2 (sumConsEq coef2p3p3p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
            decide
          change ([classSum 304888344611713860501504000000 beta2 22 12 1 [3, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 11 2 [3, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 10 3 [3, 3, 3, 3, 3, 3]] : List ℤ).sum = -466794134291184860160000000000
          refine (sumConsEq coef2p3p3p3p3p3p1 (sumConsEq coef2p3p3p3p3p3p2 (sumConsEq coef2p3p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 15 1 [3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 14 2 [3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 13 3 [3, 3, 3, 3, 3]] : List ℤ).sum = -140560645818605589389869056000
        refine (sumConsEq coef2p3p3p3p3p1 (sumConsEq coef2p3p3p3p3p2 (sumConsEq coef2p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 18 1 [3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 17 2 [3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 16 3 [3, 3, 3, 3]] : List ℤ).sum = -258655029603846142429274112000
      refine (sumConsEq coef2p3p3p3p1 (sumConsEq coef2p3p3p3p2 (sumConsEq coef2p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 21 1 [3, 3, 1], classSum 304888344611713860501504000000 beta2 25 20 2 [3, 3, 2], classSum 304888344611713860501504000000 beta2 25 19 3 [3, 3, 3]] : List ℤ).sum = 2187472142625073221674992435200
    refine (sumConsEq coef2p3p3p1 (sumConsEq coef2p3p3p2 (sumConsEq coef2p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 24 1 [3, 1], classSum 304888344611713860501504000000 beta2 26 23 2 [3, 2], classSum 304888344611713860501504000000 beta2 26 22 3 [3, 3]] : List ℤ).sum = 13850002397588326908942805401600
  refine (sumConsEq coef2p3p1 (sumConsEq coef2p3p2 (sumConsEq coef2p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p4 :
    classSum 304888344611713860501504000000 beta2 27 24 4 [4] = -26676936477533465763471588556800 := by
  have coef2p4p1 : classSum 304888344611713860501504000000 beta2 26 23 1 [4, 1] = -98966923983295876921801343155200 := by
    decide +kernel
  have coef2p4p2 : classSum 304888344611713860501504000000 beta2 26 22 2 [4, 2] = 68726630884972263867708460416000 := by
    have coef2p4p2p1 : classSum 304888344611713860501504000000 beta2 25 21 1 [4, 2, 1] = 103429637189380174949830794240000 := by
      decide +kernel
    have coef2p4p2p2 : classSum 304888344611713860501504000000 beta2 25 20 2 [4, 2, 2] = -34703006304407911082122333824000 := by
      have coef2p4p2p2p1 : classSum 304888344611713860501504000000 beta2 24 19 1 [4, 2, 2, 1] = -36877891480361543820056808960000 := by
        decide +kernel
      have coef2p4p2p2p2 : classSum 304888344611713860501504000000 beta2 24 18 2 [4, 2, 2, 2] = 2174885175953632737934475136000 := by
        have coef2p4p2p2p2p1 : classSum 304888344611713860501504000000 beta2 23 17 1 [4, 2, 2, 2, 1] = 7119857262600830323025049600000 := by
          decide +kernel
        have coef2p4p2p2p2p2 : classSum 304888344611713860501504000000 beta2 23 16 2 [4, 2, 2, 2, 2] = -4944972086647197585090574464000 := by
          have coef2p4p2p2p2p2p1 : classSum 304888344611713860501504000000 beta2 22 15 1 [4, 2, 2, 2, 2, 1] = -1010988275240686432219770240000 := by
            decide +kernel
          have coef2p4p2p2p2p2p2 : classSum 304888344611713860501504000000 beta2 22 14 2 [4, 2, 2, 2, 2, 2] = -3933983811406511152870804224000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 15 1 [4, 2, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 22 14 2 [4, 2, 2, 2, 2, 2]] : List ℤ).sum = -4944972086647197585090574464000
          refine (sumConsEq coef2p4p2p2p2p2p1 (sumConsEq coef2p4p2p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 17 1 [4, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 23 16 2 [4, 2, 2, 2, 2]] : List ℤ).sum = 2174885175953632737934475136000
        refine (sumConsEq coef2p4p2p2p2p1 (sumConsEq coef2p4p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 19 1 [4, 2, 2, 1], classSum 304888344611713860501504000000 beta2 24 18 2 [4, 2, 2, 2]] : List ℤ).sum = -34703006304407911082122333824000
      refine (sumConsEq coef2p4p2p2p1 (sumConsEq coef2p4p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 21 1 [4, 2, 1], classSum 304888344611713860501504000000 beta2 25 20 2 [4, 2, 2]] : List ℤ).sum = 68726630884972263867708460416000
    refine (sumConsEq coef2p4p2p1 (sumConsEq coef2p4p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef2p4p3 : classSum 304888344611713860501504000000 beta2 26 21 3 [4, 3] = -1434173958826131812166343065600 := by
    have coef2p4p3p1 : classSum 304888344611713860501504000000 beta2 25 20 1 [4, 3, 1] = -1654869949269353508774155673600 := by
      decide +kernel
    have coef2p4p3p2 : classSum 304888344611713860501504000000 beta2 25 19 2 [4, 3, 2] = 971270600139679449694436352000 := by
      have coef2p4p3p2p1 : classSum 304888344611713860501504000000 beta2 24 18 1 [4, 3, 2, 1] = 927134219337859435958415360000 := by
        decide +kernel
      have coef2p4p3p2p2 : classSum 304888344611713860501504000000 beta2 24 17 2 [4, 3, 2, 2] = 44136380801820013736020992000 := by
        have coef2p4p3p2p2p1 : classSum 304888344611713860501504000000 beta2 23 16 1 [4, 3, 2, 2, 1] = -26200153691004971936434176000 := by
          decide +kernel
        have coef2p4p3p2p2p2 : classSum 304888344611713860501504000000 beta2 23 15 2 [4, 3, 2, 2, 2] = 70336534492824985672455168000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 16 1 [4, 3, 2, 2, 1], classSum 304888344611713860501504000000 beta2 23 15 2 [4, 3, 2, 2, 2]] : List ℤ).sum = 44136380801820013736020992000
        refine (sumConsEq coef2p4p3p2p2p1 (sumConsEq coef2p4p3p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 18 1 [4, 3, 2, 1], classSum 304888344611713860501504000000 beta2 24 17 2 [4, 3, 2, 2]] : List ℤ).sum = 971270600139679449694436352000
      refine (sumConsEq coef2p4p3p2p1 (sumConsEq coef2p4p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef2p4p3p3 : classSum 304888344611713860501504000000 beta2 25 18 3 [4, 3, 3] = -750574609696457753086623744000 := by
      have coef2p4p3p3p1 : classSum 304888344611713860501504000000 beta2 24 17 1 [4, 3, 3, 1] = -142827418476523513724479488000 := by
        decide +kernel
      have coef2p4p3p3p2 : classSum 304888344611713860501504000000 beta2 24 16 2 [4, 3, 3, 2] = 341731537439136474611165184000 := by
        have coef2p4p3p3p2p1 : classSum 304888344611713860501504000000 beta2 23 15 1 [4, 3, 3, 2, 1] = 223292720826906584491782144000 := by
          decide +kernel
        have coef2p4p3p3p2p2 : classSum 304888344611713860501504000000 beta2 23 14 2 [4, 3, 3, 2, 2] = 118438816612229890119383040000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 15 1 [4, 3, 3, 2, 1], classSum 304888344611713860501504000000 beta2 23 14 2 [4, 3, 3, 2, 2]] : List ℤ).sum = 341731537439136474611165184000
        refine (sumConsEq coef2p4p3p3p2p1 (sumConsEq coef2p4p3p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      have coef2p4p3p3p3 : classSum 304888344611713860501504000000 beta2 24 15 3 [4, 3, 3, 3] = -949478728659070713973309440000 := by
        have coef2p4p3p3p3p1 : classSum 304888344611713860501504000000 beta2 23 14 1 [4, 3, 3, 3, 1] = -856195527468000645583257600000 := by
          decide +kernel
        have coef2p4p3p3p3p2 : classSum 304888344611713860501504000000 beta2 23 13 2 [4, 3, 3, 3, 2] = -101503708204022892245237760000 := by
          decide +kernel
        have coef2p4p3p3p3p3 : classSum 304888344611713860501504000000 beta2 23 12 3 [4, 3, 3, 3, 3] = 8220507012952823855185920000 := by
          have coef2p4p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 11 1 [4, 3, 3, 3, 3, 1] = -29454540099019711016140800000 := by
            decide +kernel
          have coef2p4p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 10 2 [4, 3, 3, 3, 3, 2] = 38364314539746787558686720000 := by
            decide +kernel
          have coef2p4p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 9 3 [4, 3, 3, 3, 3, 3] = -689267427774252687360000000 := by
            have coef2p4p3p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 21 8 1 [4, 3, 3, 3, 3, 3, 1] = 3468508833782737704960000000 := by
              decide +kernel
            have coef2p4p3p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 21 7 2 [4, 3, 3, 3, 3, 3, 2] = -23268480684902109296640000000 := by
              decide +kernel
            have coef2p4p3p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 21 6 3 [4, 3, 3, 3, 3, 3, 3] = 19110704423345118904320000000 := by
              decide +kernel
            change ([classSum 304888344611713860501504000000 beta2 21 8 1 [4, 3, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 21 7 2 [4, 3, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 21 6 3 [4, 3, 3, 3, 3, 3, 3]] : List ℤ).sum = -689267427774252687360000000
            refine (sumConsEq coef2p4p3p3p3p3p3p1 (sumConsEq coef2p4p3p3p3p3p3p2 (sumConsEq coef2p4p3p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
            decide
          change ([classSum 304888344611713860501504000000 beta2 22 11 1 [4, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 10 2 [4, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 9 3 [4, 3, 3, 3, 3, 3]] : List ℤ).sum = 8220507012952823855185920000
          refine (sumConsEq coef2p4p3p3p3p3p1 (sumConsEq coef2p4p3p3p3p3p2 (sumConsEq coef2p4p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 14 1 [4, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 13 2 [4, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 12 3 [4, 3, 3, 3, 3]] : List ℤ).sum = -949478728659070713973309440000
        refine (sumConsEq coef2p4p3p3p3p1 (sumConsEq coef2p4p3p3p3p2 (sumConsEq coef2p4p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 17 1 [4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 16 2 [4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 15 3 [4, 3, 3, 3]] : List ℤ).sum = -750574609696457753086623744000
      refine (sumConsEq coef2p4p3p3p1 (sumConsEq coef2p4p3p3p2 (sumConsEq coef2p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 20 1 [4, 3, 1], classSum 304888344611713860501504000000 beta2 25 19 2 [4, 3, 2], classSum 304888344611713860501504000000 beta2 25 18 3 [4, 3, 3]] : List ℤ).sum = -1434173958826131812166343065600
    refine (sumConsEq coef2p4p3p1 (sumConsEq coef2p4p3p2 (sumConsEq coef2p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p4p4 : classSum 304888344611713860501504000000 beta2 26 20 4 [4, 4] = 4997530579616279102787637248000 := by
    have coef2p4p4p1 : classSum 304888344611713860501504000000 beta2 25 19 1 [4, 4, 1] = 4228866680379253056172828800000 := by
      decide +kernel
    have coef2p4p4p2 : classSum 304888344611713860501504000000 beta2 25 18 2 [4, 4, 2] = 459277532467188760505980800000 := by
      have coef2p4p4p2p1 : classSum 304888344611713860501504000000 beta2 24 17 1 [4, 4, 2, 1] = -1121485765727327196385373184000 := by
        decide +kernel
      have coef2p4p4p2p2 : classSum 304888344611713860501504000000 beta2 24 16 2 [4, 4, 2, 2] = 1580763298194515956891353984000 := by
        have coef2p4p4p2p2p1 : classSum 304888344611713860501504000000 beta2 23 15 1 [4, 4, 2, 2, 1] = -188319256105090156087257216000 := by
          decide +kernel
        have coef2p4p4p2p2p2 : classSum 304888344611713860501504000000 beta2 23 14 2 [4, 4, 2, 2, 2] = 1769082554299606112978611200000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 15 1 [4, 4, 2, 2, 1], classSum 304888344611713860501504000000 beta2 23 14 2 [4, 4, 2, 2, 2]] : List ℤ).sum = 1580763298194515956891353984000
        refine (sumConsEq coef2p4p4p2p2p1 (sumConsEq coef2p4p4p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 17 1 [4, 4, 2, 1], classSum 304888344611713860501504000000 beta2 24 16 2 [4, 4, 2, 2]] : List ℤ).sum = 459277532467188760505980800000
      refine (sumConsEq coef2p4p4p2p1 (sumConsEq coef2p4p4p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef2p4p4p3 : classSum 304888344611713860501504000000 beta2 25 17 3 [4, 4, 3] = 584901418910430432367484928000 := by
      have coef2p4p4p3p1 : classSum 304888344611713860501504000000 beta2 24 16 1 [4, 4, 3, 1] = 344906743477556953729580544000 := by
        decide +kernel
      have coef2p4p4p3p2 : classSum 304888344611713860501504000000 beta2 24 15 2 [4, 4, 3, 2] = 169851682300830596978655744000 := by
        decide +kernel
      have coef2p4p4p3p3 : classSum 304888344611713860501504000000 beta2 24 14 3 [4, 4, 3, 3] = 70142993132042881659248640000 := by
        have coef2p4p4p3p3p1 : classSum 304888344611713860501504000000 beta2 23 13 1 [4, 4, 3, 3, 1] = 104565025139221799354442240000 := by
          decide +kernel
        have coef2p4p4p3p3p2 : classSum 304888344611713860501504000000 beta2 23 12 2 [4, 4, 3, 3, 2] = -2449467722531673619776000000 := by
          decide +kernel
        have coef2p4p4p3p3p3 : classSum 304888344611713860501504000000 beta2 23 11 3 [4, 4, 3, 3, 3] = -31972564284647244075417600000 := by
          have coef2p4p4p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 10 1 [4, 4, 3, 3, 3, 1] = 4688730008121242603520000000 := by
            decide +kernel
          have coef2p4p4p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 9 2 [4, 4, 3, 3, 3, 2] = -7233153716162029617561600000 := by
            decide +kernel
          have coef2p4p4p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 8 3 [4, 4, 3, 3, 3, 3] = -29428140576606457061376000000 := by
            have coef2p4p4p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 21 7 1 [4, 4, 3, 3, 3, 3, 1] = -3132043639073522933760000000 := by
              decide +kernel
            have coef2p4p4p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 21 6 2 [4, 4, 3, 3, 3, 3, 2] = 3208594333083665670144000000 := by
              decide +kernel
            have coef2p4p4p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 21 5 3 [4, 4, 3, 3, 3, 3, 3] = -29504691270616599797760000000 := by
              decide +kernel
            change ([classSum 304888344611713860501504000000 beta2 21 7 1 [4, 4, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 21 6 2 [4, 4, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 21 5 3 [4, 4, 3, 3, 3, 3, 3]] : List ℤ).sum = -29428140576606457061376000000
            refine (sumConsEq coef2p4p4p3p3p3p3p1 (sumConsEq coef2p4p4p3p3p3p3p2 (sumConsEq coef2p4p4p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
            decide
          change ([classSum 304888344611713860501504000000 beta2 22 10 1 [4, 4, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 9 2 [4, 4, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 8 3 [4, 4, 3, 3, 3, 3]] : List ℤ).sum = -31972564284647244075417600000
          refine (sumConsEq coef2p4p4p3p3p3p1 (sumConsEq coef2p4p4p3p3p3p2 (sumConsEq coef2p4p4p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 13 1 [4, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 12 2 [4, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 11 3 [4, 4, 3, 3, 3]] : List ℤ).sum = 70142993132042881659248640000
        refine (sumConsEq coef2p4p4p3p3p1 (sumConsEq coef2p4p4p3p3p2 (sumConsEq coef2p4p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 16 1 [4, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 15 2 [4, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 14 3 [4, 4, 3, 3]] : List ℤ).sum = 584901418910430432367484928000
      refine (sumConsEq coef2p4p4p3p1 (sumConsEq coef2p4p4p3p2 (sumConsEq coef2p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p4p4p4 : classSum 304888344611713860501504000000 beta2 25 16 4 [4, 4, 4] = -275515052140593146258657280000 := by
      have coef2p4p4p4p1 : classSum 304888344611713860501504000000 beta2 24 15 1 [4, 4, 4, 1] = -44420041748249919603371520000 := by
        decide +kernel
      have coef2p4p4p4p2 : classSum 304888344611713860501504000000 beta2 24 14 2 [4, 4, 4, 2] = -283599588730706815384097280000 := by
        decide +kernel
      have coef2p4p4p4p3 : classSum 304888344611713860501504000000 beta2 24 13 3 [4, 4, 4, 3] = -5946532594311800096686080000 := by
        have coef2p4p4p4p3p1 : classSum 304888344611713860501504000000 beta2 23 12 1 [4, 4, 4, 3, 1] = -16634386457074859760967680000 := by
          decide +kernel
        have coef2p4p4p4p3p2 : classSum 304888344611713860501504000000 beta2 23 11 2 [4, 4, 4, 3, 2] = -644636194894558695628800000 := by
          decide +kernel
        have coef2p4p4p4p3p3 : classSum 304888344611713860501504000000 beta2 23 10 3 [4, 4, 4, 3, 3] = 11332490057657618359910400000 := by
          have coef2p4p4p4p3p3p1 : classSum 304888344611713860501504000000 beta2 22 9 1 [4, 4, 4, 3, 3, 1] = -7081230928765985671680000000 := by
            decide +kernel
          have coef2p4p4p4p3p3p2 : classSum 304888344611713860501504000000 beta2 22 8 2 [4, 4, 4, 3, 3, 2] = 416839533648827543654400000 := by
            decide +kernel
          have coef2p4p4p4p3p3p3 : classSum 304888344611713860501504000000 beta2 22 7 3 [4, 4, 4, 3, 3, 3] = 17996881452774776487936000000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 9 1 [4, 4, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 8 2 [4, 4, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 7 3 [4, 4, 4, 3, 3, 3]] : List ℤ).sum = 11332490057657618359910400000
          refine (sumConsEq coef2p4p4p4p3p3p1 (sumConsEq coef2p4p4p4p3p3p2 (sumConsEq coef2p4p4p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 12 1 [4, 4, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 11 2 [4, 4, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 10 3 [4, 4, 4, 3, 3]] : List ℤ).sum = -5946532594311800096686080000
        refine (sumConsEq coef2p4p4p4p3p1 (sumConsEq coef2p4p4p4p3p2 (sumConsEq coef2p4p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p4p4p4p4 : classSum 304888344611713860501504000000 beta2 24 12 4 [4, 4, 4, 4] = 58451110932675388825497600000 := by
        have coef2p4p4p4p4p1 : classSum 304888344611713860501504000000 beta2 23 11 1 [4, 4, 4, 4, 1] = 37086607935732328022649600000 := by
          decide +kernel
        have coef2p4p4p4p4p2 : classSum 304888344611713860501504000000 beta2 23 10 2 [4, 4, 4, 4, 2] = 32592704403324970986681600000 := by
          decide +kernel
        have coef2p4p4p4p4p3 : classSum 304888344611713860501504000000 beta2 23 9 3 [4, 4, 4, 4, 3] = -11228201406381910183833600000 := by
          have coef2p4p4p4p4p3p1 : classSum 304888344611713860501504000000 beta2 22 8 1 [4, 4, 4, 4, 3, 1] = 1133075716466058997632000000 := by
            decide +kernel
          have coef2p4p4p4p4p3p2 : classSum 304888344611713860501504000000 beta2 22 7 2 [4, 4, 4, 4, 3, 2] = -11984136592403791880064000000 := by
            decide +kernel
          have coef2p4p4p4p4p3p3 : classSum 304888344611713860501504000000 beta2 22 6 3 [4, 4, 4, 4, 3, 3] = -377140530444177301401600000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 8 1 [4, 4, 4, 4, 3, 1], classSum 304888344611713860501504000000 beta2 22 7 2 [4, 4, 4, 4, 3, 2], classSum 304888344611713860501504000000 beta2 22 6 3 [4, 4, 4, 4, 3, 3]] : List ℤ).sum = -11228201406381910183833600000
          refine (sumConsEq coef2p4p4p4p4p3p1 (sumConsEq coef2p4p4p4p4p3p2 (sumConsEq coef2p4p4p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        have coef2p4p4p4p4p4 : classSum 304888344611713860501504000000 beta2 23 8 4 [4, 4, 4, 4, 4] = 0 := by
          have coef2p4p4p4p4p4p1 : classSum 304888344611713860501504000000 beta2 22 7 1 [4, 4, 4, 4, 4, 1] = 0 := by
            decide +kernel
          have coef2p4p4p4p4p4p2 : classSum 304888344611713860501504000000 beta2 22 6 2 [4, 4, 4, 4, 4, 2] = 0 := by
            decide +kernel
          have coef2p4p4p4p4p4p3 : classSum 304888344611713860501504000000 beta2 22 5 3 [4, 4, 4, 4, 4, 3] = 0 := by
            decide +kernel
          have coef2p4p4p4p4p4p4 : classSum 304888344611713860501504000000 beta2 22 4 4 [4, 4, 4, 4, 4, 4] = 0 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 7 1 [4, 4, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 22 6 2 [4, 4, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 22 5 3 [4, 4, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 22 4 4 [4, 4, 4, 4, 4, 4]] : List ℤ).sum = 0
          refine (sumConsEq coef2p4p4p4p4p4p1 (sumConsEq coef2p4p4p4p4p4p2 (sumConsEq coef2p4p4p4p4p4p3 (sumConsEq coef2p4p4p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 11 1 [4, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 10 2 [4, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 9 3 [4, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 8 4 [4, 4, 4, 4, 4]] : List ℤ).sum = 58451110932675388825497600000
        refine (sumConsEq coef2p4p4p4p4p1 (sumConsEq coef2p4p4p4p4p2 (sumConsEq coef2p4p4p4p4p3 (sumConsEq coef2p4p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 15 1 [4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 14 2 [4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 13 3 [4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 12 4 [4, 4, 4, 4]] : List ℤ).sum = -275515052140593146258657280000
      refine (sumConsEq coef2p4p4p4p1 (sumConsEq coef2p4p4p4p2 (sumConsEq coef2p4p4p4p3 (sumConsEq coef2p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 19 1 [4, 4, 1], classSum 304888344611713860501504000000 beta2 25 18 2 [4, 4, 2], classSum 304888344611713860501504000000 beta2 25 17 3 [4, 4, 3], classSum 304888344611713860501504000000 beta2 25 16 4 [4, 4, 4]] : List ℤ).sum = 4997530579616279102787637248000
    refine (sumConsEq coef2p4p4p1 (sumConsEq coef2p4p4p2 (sumConsEq coef2p4p4p3 (sumConsEq coef2p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 23 1 [4, 1], classSum 304888344611713860501504000000 beta2 26 22 2 [4, 2], classSum 304888344611713860501504000000 beta2 26 21 3 [4, 3], classSum 304888344611713860501504000000 beta2 26 20 4 [4, 4]] : List ℤ).sum = -26676936477533465763471588556800
  refine (sumConsEq coef2p4p1 (sumConsEq coef2p4p2 (sumConsEq coef2p4p3 (sumConsEq coef2p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p5 :
    classSum 304888344611713860501504000000 beta2 27 23 5 [5] = -2808919776625241585485558579200 := by
  have coef2p5p1 : classSum 304888344611713860501504000000 beta2 26 22 1 [5, 1] = 13892256813106028035711992960000 := by
    decide +kernel
  have coef2p5p2 : classSum 304888344611713860501504000000 beta2 26 21 2 [5, 2] = -24810283548020431967552536089600 := by
    have coef2p5p2p1 : classSum 304888344611713860501504000000 beta2 25 20 1 [5, 2, 1] = -42566707804883364355332119040000 := by
      decide +kernel
    have coef2p5p2p2 : classSum 304888344611713860501504000000 beta2 25 19 2 [5, 2, 2] = 17756424256862932387779582950400 := by
      have coef2p5p2p2p1 : classSum 304888344611713860501504000000 beta2 24 18 1 [5, 2, 2, 1] = 22145348034837811365474372480000 := by
        decide +kernel
      have coef2p5p2p2p2 : classSum 304888344611713860501504000000 beta2 24 17 2 [5, 2, 2, 2] = -4388923777974878977694789529600 := by
        have coef2p5p2p2p2p1 : classSum 304888344611713860501504000000 beta2 23 16 1 [5, 2, 2, 2, 1] = -4827519053353756950745998643200 := by
          decide +kernel
        have coef2p5p2p2p2p2 : classSum 304888344611713860501504000000 beta2 23 15 2 [5, 2, 2, 2, 2] = 438595275378877973051209113600 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 16 1 [5, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 23 15 2 [5, 2, 2, 2, 2]] : List ℤ).sum = -4388923777974878977694789529600
        refine (sumConsEq coef2p5p2p2p2p1 (sumConsEq coef2p5p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 18 1 [5, 2, 2, 1], classSum 304888344611713860501504000000 beta2 24 17 2 [5, 2, 2, 2]] : List ℤ).sum = 17756424256862932387779582950400
      refine (sumConsEq coef2p5p2p2p1 (sumConsEq coef2p5p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 20 1 [5, 2, 1], classSum 304888344611713860501504000000 beta2 25 19 2 [5, 2, 2]] : List ℤ).sum = -24810283548020431967552536089600
    refine (sumConsEq coef2p5p2p1 (sumConsEq coef2p5p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef2p5p3 : classSum 304888344611713860501504000000 beta2 26 20 3 [5, 3] = 4889866975013357384015698329600 := by
    have coef2p5p3p1 : classSum 304888344611713860501504000000 beta2 25 19 1 [5, 3, 1] = 4683804159650946772702740480000 := by
      decide +kernel
    have coef2p5p3p2 : classSum 304888344611713860501504000000 beta2 25 18 2 [5, 3, 2] = -448303683219540081222146457600 := by
      have coef2p5p3p2p1 : classSum 304888344611713860501504000000 beta2 24 17 1 [5, 3, 2, 1] = -434772581290264821704196096000 := by
        decide +kernel
      have coef2p5p3p2p2 : classSum 304888344611713860501504000000 beta2 24 16 2 [5, 3, 2, 2] = -13531101929275259517950361600 := by
        have coef2p5p3p2p2p1 : classSum 304888344611713860501504000000 beta2 23 15 1 [5, 3, 2, 2, 1] = -4317957044180496790378905600 := by
          decide +kernel
        have coef2p5p3p2p2p2 : classSum 304888344611713860501504000000 beta2 23 14 2 [5, 3, 2, 2, 2] = -9213144885094762727571456000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 15 1 [5, 3, 2, 2, 1], classSum 304888344611713860501504000000 beta2 23 14 2 [5, 3, 2, 2, 2]] : List ℤ).sum = -13531101929275259517950361600
        refine (sumConsEq coef2p5p3p2p2p1 (sumConsEq coef2p5p3p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 17 1 [5, 3, 2, 1], classSum 304888344611713860501504000000 beta2 24 16 2 [5, 3, 2, 2]] : List ℤ).sum = -448303683219540081222146457600
      refine (sumConsEq coef2p5p3p2p1 (sumConsEq coef2p5p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef2p5p3p3 : classSum 304888344611713860501504000000 beta2 25 17 3 [5, 3, 3] = 654366498581950692535104307200 := by
      have coef2p5p3p3p1 : classSum 304888344611713860501504000000 beta2 24 16 1 [5, 3, 3, 1] = 550900438983613410426672537600 := by
        decide +kernel
      have coef2p5p3p3p2 : classSum 304888344611713860501504000000 beta2 24 15 2 [5, 3, 3, 2] = 267197916778411357581876633600 := by
        decide +kernel
      have coef2p5p3p3p3 : classSum 304888344611713860501504000000 beta2 24 14 3 [5, 3, 3, 3] = -163731857180074075473444864000 := by
        have coef2p5p3p3p3p1 : classSum 304888344611713860501504000000 beta2 23 13 1 [5, 3, 3, 3, 1] = -162013465758678393785942016000 := by
          decide +kernel
        have coef2p5p3p3p3p2 : classSum 304888344611713860501504000000 beta2 23 12 2 [5, 3, 3, 3, 2] = 30945136646106901625831424000 := by
          decide +kernel
        have coef2p5p3p3p3p3 : classSum 304888344611713860501504000000 beta2 23 11 3 [5, 3, 3, 3, 3] = -32663528067502583313334272000 := by
          have coef2p5p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 10 1 [5, 3, 3, 3, 3, 1] = 10233232049485823643353088000 := by
            decide +kernel
          have coef2p5p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 9 2 [5, 3, 3, 3, 3, 2] = -5517616358865051288207360000 := by
            decide +kernel
          have coef2p5p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 8 3 [5, 3, 3, 3, 3, 3] = -37379143758123355668480000000 := by
            have coef2p5p3p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 21 7 1 [5, 3, 3, 3, 3, 3, 1] = -222183721639194771456000000 := by
              decide +kernel
            have coef2p5p3p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 21 6 2 [5, 3, 3, 3, 3, 3, 2] = 13309240580543922094080000000 := by
              decide +kernel
            have coef2p5p3p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 21 5 3 [5, 3, 3, 3, 3, 3, 3] = -50466200617028082991104000000 := by
              decide +kernel
            change ([classSum 304888344611713860501504000000 beta2 21 7 1 [5, 3, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 21 6 2 [5, 3, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 21 5 3 [5, 3, 3, 3, 3, 3, 3]] : List ℤ).sum = -37379143758123355668480000000
            refine (sumConsEq coef2p5p3p3p3p3p3p1 (sumConsEq coef2p5p3p3p3p3p3p2 (sumConsEq coef2p5p3p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
            decide
          change ([classSum 304888344611713860501504000000 beta2 22 10 1 [5, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 9 2 [5, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 8 3 [5, 3, 3, 3, 3, 3]] : List ℤ).sum = -32663528067502583313334272000
          refine (sumConsEq coef2p5p3p3p3p3p1 (sumConsEq coef2p5p3p3p3p3p2 (sumConsEq coef2p5p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 13 1 [5, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 12 2 [5, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 11 3 [5, 3, 3, 3, 3]] : List ℤ).sum = -163731857180074075473444864000
        refine (sumConsEq coef2p5p3p3p3p1 (sumConsEq coef2p5p3p3p3p2 (sumConsEq coef2p5p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 16 1 [5, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 15 2 [5, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 14 3 [5, 3, 3, 3]] : List ℤ).sum = 654366498581950692535104307200
      refine (sumConsEq coef2p5p3p3p1 (sumConsEq coef2p5p3p3p2 (sumConsEq coef2p5p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 19 1 [5, 3, 1], classSum 304888344611713860501504000000 beta2 25 18 2 [5, 3, 2], classSum 304888344611713860501504000000 beta2 25 17 3 [5, 3, 3]] : List ℤ).sum = 4889866975013357384015698329600
    refine (sumConsEq coef2p5p3p1 (sumConsEq coef2p5p3p2 (sumConsEq coef2p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p5p4 : classSum 304888344611713860501504000000 beta2 26 19 4 [5, 4] = -48659521243404942440246476800 := by
    have coef2p5p4p1 : classSum 304888344611713860501504000000 beta2 25 18 1 [5, 4, 1] = -268151034872989020297620275200 := by
      decide +kernel
    have coef2p5p4p2 : classSum 304888344611713860501504000000 beta2 25 17 2 [5, 4, 2] = 57237418583431816049768448000 := by
      have coef2p5p4p2p1 : classSum 304888344611713860501504000000 beta2 24 16 1 [5, 4, 2, 1] = 10195846873046437293250560000 := by
        decide +kernel
      have coef2p5p4p2p2 : classSum 304888344611713860501504000000 beta2 24 15 2 [5, 4, 2, 2] = 47041571710385378756517888000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 16 1 [5, 4, 2, 1], classSum 304888344611713860501504000000 beta2 24 15 2 [5, 4, 2, 2]] : List ℤ).sum = 57237418583431816049768448000
      refine (sumConsEq coef2p5p4p2p1 (sumConsEq coef2p5p4p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef2p5p4p3 : classSum 304888344611713860501504000000 beta2 25 16 3 [5, 4, 3] = 258863918793425674902267494400 := by
      have coef2p5p4p3p1 : classSum 304888344611713860501504000000 beta2 24 15 1 [5, 4, 3, 1] = 100622053902732177602897510400 := by
        decide +kernel
      have coef2p5p4p3p2 : classSum 304888344611713860501504000000 beta2 24 14 2 [5, 4, 3, 2] = 108391365862132553889841152000 := by
        decide +kernel
      have coef2p5p4p3p3 : classSum 304888344611713860501504000000 beta2 24 13 3 [5, 4, 3, 3] = 49850499028560943409528832000 := by
        have coef2p5p4p3p3p1 : classSum 304888344611713860501504000000 beta2 23 12 1 [5, 4, 3, 3, 1] = 43704884218390131372539904000 := by
          decide +kernel
        have coef2p5p4p3p3p2 : classSum 304888344611713860501504000000 beta2 23 11 2 [5, 4, 3, 3, 2] = -41187210310180644723965952000 := by
          decide +kernel
        have coef2p5p4p3p3p3 : classSum 304888344611713860501504000000 beta2 23 10 3 [5, 4, 3, 3, 3] = 47332825120351456760954880000 := by
          have coef2p5p4p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 9 1 [5, 4, 3, 3, 3, 1] = -252617290233471030067200000 := by
            decide +kernel
          have coef2p5p4p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 8 2 [5, 4, 3, 3, 3, 2] = -44474086129795121479680000 := by
            decide +kernel
          have coef2p5p4p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 7 3 [5, 4, 3, 3, 3, 3] = 47629916496714722912501760000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 9 1 [5, 4, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 8 2 [5, 4, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 7 3 [5, 4, 3, 3, 3, 3]] : List ℤ).sum = 47332825120351456760954880000
          refine (sumConsEq coef2p5p4p3p3p3p1 (sumConsEq coef2p5p4p3p3p3p2 (sumConsEq coef2p5p4p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 12 1 [5, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 11 2 [5, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 10 3 [5, 4, 3, 3, 3]] : List ℤ).sum = 49850499028560943409528832000
        refine (sumConsEq coef2p5p4p3p3p1 (sumConsEq coef2p5p4p3p3p2 (sumConsEq coef2p5p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 15 1 [5, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 14 2 [5, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 13 3 [5, 4, 3, 3]] : List ℤ).sum = 258863918793425674902267494400
      refine (sumConsEq coef2p5p4p3p1 (sumConsEq coef2p5p4p3p2 (sumConsEq coef2p5p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p5p4p4 : classSum 304888344611713860501504000000 beta2 25 15 4 [5, 4, 4] = -96609823747273413094662144000 := by
      have coef2p5p4p4p1 : classSum 304888344611713860501504000000 beta2 24 14 1 [5, 4, 4, 1] = -2578045916442726611481600000 := by
        decide +kernel
      have coef2p5p4p4p2 : classSum 304888344611713860501504000000 beta2 24 13 2 [5, 4, 4, 2] = 15749292979674462541132800000 := by
        decide +kernel
      have coef2p5p4p4p3 : classSum 304888344611713860501504000000 beta2 24 12 3 [5, 4, 4, 3] = -1297306139009059887611904000 := by
        have coef2p5p4p4p3p1 : classSum 304888344611713860501504000000 beta2 23 11 1 [5, 4, 4, 3, 1] = 7511789246379387010449408000 := by
          decide +kernel
        have coef2p5p4p4p3p2 : classSum 304888344611713860501504000000 beta2 23 10 2 [5, 4, 4, 3, 2] = -1772835655490797823557632000 := by
          decide +kernel
        have coef2p5p4p4p3p3 : classSum 304888344611713860501504000000 beta2 23 9 3 [5, 4, 4, 3, 3] = -7036259729897649074503680000 := by
          have coef2p5p4p4p3p3p1 : classSum 304888344611713860501504000000 beta2 22 8 1 [5, 4, 4, 3, 3, 1] = -1303429600455749276590080000 := by
            decide +kernel
          have coef2p5p4p4p3p3p2 : classSum 304888344611713860501504000000 beta2 22 7 2 [5, 4, 4, 3, 3, 2] = -1098339088661990035660800000 := by
            decide +kernel
          have coef2p5p4p4p3p3p3 : classSum 304888344611713860501504000000 beta2 22 6 3 [5, 4, 4, 3, 3, 3] = -4634491040779909762252800000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 8 1 [5, 4, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 7 2 [5, 4, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 6 3 [5, 4, 4, 3, 3, 3]] : List ℤ).sum = -7036259729897649074503680000
          refine (sumConsEq coef2p5p4p4p3p3p1 (sumConsEq coef2p5p4p4p3p3p2 (sumConsEq coef2p5p4p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 11 1 [5, 4, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 10 2 [5, 4, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 9 3 [5, 4, 4, 3, 3]] : List ℤ).sum = -1297306139009059887611904000
        refine (sumConsEq coef2p5p4p4p3p1 (sumConsEq coef2p5p4p4p3p2 (sumConsEq coef2p5p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p5p4p4p4 : classSum 304888344611713860501504000000 beta2 24 11 4 [5, 4, 4, 4] = -108483764671496089136701440000 := by
        have coef2p5p4p4p4p1 : classSum 304888344611713860501504000000 beta2 23 10 1 [5, 4, 4, 4, 1] = -107660293919308201254543360000 := by
          decide +kernel
        have coef2p5p4p4p4p2 : classSum 304888344611713860501504000000 beta2 23 9 2 [5, 4, 4, 4, 2] = -457105665470687075082240000 := by
          decide +kernel
        have coef2p5p4p4p4p3 : classSum 304888344611713860501504000000 beta2 23 8 3 [5, 4, 4, 4, 3] = -825739266656725038858240000 := by
          have coef2p5p4p4p4p3p1 : classSum 304888344611713860501504000000 beta2 22 7 1 [5, 4, 4, 4, 3, 1] = -3525271484572941512048640000 := by
            decide +kernel
          have coef2p5p4p4p4p3p2 : classSum 304888344611713860501504000000 beta2 22 6 2 [5, 4, 4, 4, 3, 2] = -1746756141004610659123200000 := by
            decide +kernel
          have coef2p5p4p4p4p3p3 : classSum 304888344611713860501504000000 beta2 22 5 3 [5, 4, 4, 4, 3, 3] = 4446288358920827132313600000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 7 1 [5, 4, 4, 4, 3, 1], classSum 304888344611713860501504000000 beta2 22 6 2 [5, 4, 4, 4, 3, 2], classSum 304888344611713860501504000000 beta2 22 5 3 [5, 4, 4, 4, 3, 3]] : List ℤ).sum = -825739266656725038858240000
          refine (sumConsEq coef2p5p4p4p4p3p1 (sumConsEq coef2p5p4p4p4p3p2 (sumConsEq coef2p5p4p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        have coef2p5p4p4p4p4 : classSum 304888344611713860501504000000 beta2 23 7 4 [5, 4, 4, 4, 4] = 459374179939524231782400000 := by
          have coef2p5p4p4p4p4p1 : classSum 304888344611713860501504000000 beta2 22 6 1 [5, 4, 4, 4, 4, 1] = 905987965991839457126400000 := by
            decide +kernel
          have coef2p5p4p4p4p4p2 : classSum 304888344611713860501504000000 beta2 22 5 2 [5, 4, 4, 4, 4, 2] = 267968271631389135206400000 := by
            decide +kernel
          have coef2p5p4p4p4p4p3 : classSum 304888344611713860501504000000 beta2 22 4 3 [5, 4, 4, 4, 4, 3] = -714582057683704360550400000 := by
            decide +kernel
          have coef2p5p4p4p4p4p4 : classSum 304888344611713860501504000000 beta2 22 3 4 [5, 4, 4, 4, 4, 4] = 0 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 6 1 [5, 4, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 22 5 2 [5, 4, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 22 4 3 [5, 4, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 22 3 4 [5, 4, 4, 4, 4, 4]] : List ℤ).sum = 459374179939524231782400000
          refine (sumConsEq coef2p5p4p4p4p4p1 (sumConsEq coef2p5p4p4p4p4p2 (sumConsEq coef2p5p4p4p4p4p3 (sumConsEq coef2p5p4p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 10 1 [5, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 9 2 [5, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 8 3 [5, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 7 4 [5, 4, 4, 4, 4]] : List ℤ).sum = -108483764671496089136701440000
        refine (sumConsEq coef2p5p4p4p4p1 (sumConsEq coef2p5p4p4p4p2 (sumConsEq coef2p5p4p4p4p3 (sumConsEq coef2p5p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 14 1 [5, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 13 2 [5, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 12 3 [5, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 11 4 [5, 4, 4, 4]] : List ℤ).sum = -96609823747273413094662144000
      refine (sumConsEq coef2p5p4p4p1 (sumConsEq coef2p5p4p4p2 (sumConsEq coef2p5p4p4p3 (sumConsEq coef2p5p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 18 1 [5, 4, 1], classSum 304888344611713860501504000000 beta2 25 17 2 [5, 4, 2], classSum 304888344611713860501504000000 beta2 25 16 3 [5, 4, 3], classSum 304888344611713860501504000000 beta2 25 15 4 [5, 4, 4]] : List ℤ).sum = -48659521243404942440246476800
    refine (sumConsEq coef2p5p4p1 (sumConsEq coef2p5p4p2 (sumConsEq coef2p5p4p3 (sumConsEq coef2p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p5p5 : classSum 304888344611713860501504000000 beta2 26 18 5 [5, 5] = 3267899504519209904779532697600 := by
    have coef2p5p5p1 : classSum 304888344611713860501504000000 beta2 25 17 1 [5, 5, 1] = 3287818194832612257835898880000 := by
      decide +kernel
    have coef2p5p5p2 : classSum 304888344611713860501504000000 beta2 25 16 2 [5, 5, 2] = -197512127097146880222261657600 := by
      have coef2p5p5p2p1 : classSum 304888344611713860501504000000 beta2 24 15 1 [5, 5, 2, 1] = -5116452343177670622167040000 := by
        decide +kernel
      have coef2p5p5p2p2 : classSum 304888344611713860501504000000 beta2 24 14 2 [5, 5, 2, 2] = -192395674753969209600094617600 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 15 1 [5, 5, 2, 1], classSum 304888344611713860501504000000 beta2 24 14 2 [5, 5, 2, 2]] : List ℤ).sum = -197512127097146880222261657600
      refine (sumConsEq coef2p5p5p2p1 (sumConsEq coef2p5p5p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef2p5p5p3 : classSum 304888344611713860501504000000 beta2 25 15 3 [5, 5, 3] = 9591126819691517366147481600 := by
      have coef2p5p5p3p1 : classSum 304888344611713860501504000000 beta2 24 14 1 [5, 5, 3, 1] = -14163722143347991985971200000 := by
        decide +kernel
      have coef2p5p5p3p2 : classSum 304888344611713860501504000000 beta2 24 13 2 [5, 5, 3, 2] = -7747745965490177394293145600 := by
        decide +kernel
      have coef2p5p5p3p3 : classSum 304888344611713860501504000000 beta2 24 12 3 [5, 5, 3, 3] = 31502594928529686746411827200 := by
        have coef2p5p5p3p3p1 : classSum 304888344611713860501504000000 beta2 23 11 1 [5, 5, 3, 3, 1] = -968078467289728456652390400 := by
          decide +kernel
        have coef2p5p5p3p3p2 : classSum 304888344611713860501504000000 beta2 23 10 2 [5, 5, 3, 3, 2] = 28120211569078504309827993600 := by
          decide +kernel
        have coef2p5p5p3p3p3 : classSum 304888344611713860501504000000 beta2 23 9 3 [5, 5, 3, 3, 3] = 4350461826740910893236224000 := by
          have coef2p5p5p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 8 1 [5, 5, 3, 3, 3, 1] = -5927079382582734799847424000 := by
            decide +kernel
          have coef2p5p5p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 7 2 [5, 5, 3, 3, 3, 2] = 1521097764693394530779136000 := by
            decide +kernel
          have coef2p5p5p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 6 3 [5, 5, 3, 3, 3, 3] = 8756443444630251162304512000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 8 1 [5, 5, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 7 2 [5, 5, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 6 3 [5, 5, 3, 3, 3, 3]] : List ℤ).sum = 4350461826740910893236224000
          refine (sumConsEq coef2p5p5p3p3p3p1 (sumConsEq coef2p5p5p3p3p3p2 (sumConsEq coef2p5p5p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 11 1 [5, 5, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 10 2 [5, 5, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 9 3 [5, 5, 3, 3, 3]] : List ℤ).sum = 31502594928529686746411827200
        refine (sumConsEq coef2p5p5p3p3p1 (sumConsEq coef2p5p5p3p3p2 (sumConsEq coef2p5p5p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 14 1 [5, 5, 3, 1], classSum 304888344611713860501504000000 beta2 24 13 2 [5, 5, 3, 2], classSum 304888344611713860501504000000 beta2 24 12 3 [5, 5, 3, 3]] : List ℤ).sum = 9591126819691517366147481600
      refine (sumConsEq coef2p5p5p3p1 (sumConsEq coef2p5p5p3p2 (sumConsEq coef2p5p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p5p5p4 : classSum 304888344611713860501504000000 beta2 25 14 4 [5, 5, 4] = 83844415755659649619604275200 := by
      have coef2p5p5p4p1 : classSum 304888344611713860501504000000 beta2 24 13 1 [5, 5, 4, 1] = -7158678852922630215185203200 := by
        decide +kernel
      have coef2p5p5p4p2 : classSum 304888344611713860501504000000 beta2 24 12 2 [5, 5, 4, 2] = 1507234620717167462055936000 := by
        decide +kernel
      have coef2p5p5p4p3 : classSum 304888344611713860501504000000 beta2 24 11 3 [5, 5, 4, 3] = 15750084229119287501252198400 := by
        have coef2p5p5p4p3p1 : classSum 304888344611713860501504000000 beta2 23 10 1 [5, 5, 4, 3, 1] = 2613276576286675665356390400 := by
          decide +kernel
        have coef2p5p5p4p3p2 : classSum 304888344611713860501504000000 beta2 23 9 2 [5, 5, 4, 3, 2] = 4041778621505401542205440000 := by
          decide +kernel
        have coef2p5p5p4p3p3 : classSum 304888344611713860501504000000 beta2 23 8 3 [5, 5, 4, 3, 3] = 9095029031327210293690368000 := by
          have coef2p5p5p4p3p3p1 : classSum 304888344611713860501504000000 beta2 22 7 1 [5, 5, 4, 3, 3, 1] = 1378601448428660539539456000 := by
            decide +kernel
          have coef2p5p5p4p3p3p2 : classSum 304888344611713860501504000000 beta2 22 6 2 [5, 5, 4, 3, 3, 2] = 3354830430814309805309952000 := by
            decide +kernel
          have coef2p5p5p4p3p3p3 : classSum 304888344611713860501504000000 beta2 22 5 3 [5, 5, 4, 3, 3, 3] = 4361597152084239948840960000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 7 1 [5, 5, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 6 2 [5, 5, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 5 3 [5, 5, 4, 3, 3, 3]] : List ℤ).sum = 9095029031327210293690368000
          refine (sumConsEq coef2p5p5p4p3p3p1 (sumConsEq coef2p5p5p4p3p3p2 (sumConsEq coef2p5p5p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 10 1 [5, 5, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 9 2 [5, 5, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 8 3 [5, 5, 4, 3, 3]] : List ℤ).sum = 15750084229119287501252198400
        refine (sumConsEq coef2p5p5p4p3p1 (sumConsEq coef2p5p5p4p3p2 (sumConsEq coef2p5p5p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p5p5p4p4 : classSum 304888344611713860501504000000 beta2 24 10 4 [5, 5, 4, 4] = 73745775758745824871481344000 := by
        have coef2p5p5p4p4p1 : classSum 304888344611713860501504000000 beta2 23 9 1 [5, 5, 4, 4, 1] = 77142724941531544552857600000 := by
          decide +kernel
        have coef2p5p5p4p4p2 : classSum 304888344611713860501504000000 beta2 23 8 2 [5, 5, 4, 4, 2] = -1350144194702914429378560000 := by
          decide +kernel
        have coef2p5p5p4p4p3 : classSum 304888344611713860501504000000 beta2 23 7 3 [5, 5, 4, 4, 3] = -1189306518862360019337216000 := by
          decide +kernel
        have coef2p5p5p4p4p4 : classSum 304888344611713860501504000000 beta2 23 6 4 [5, 5, 4, 4, 4] = -857498469220445232660480000 := by
          have coef2p5p5p4p4p4p1 : classSum 304888344611713860501504000000 beta2 22 5 1 [5, 5, 4, 4, 4, 1] = -2794809825607377054597120000 := by
            decide +kernel
          have coef2p5p5p4p4p4p2 : classSum 304888344611713860501504000000 beta2 22 4 2 [5, 5, 4, 4, 4, 2] = 571665646146963488440320000 := by
            decide +kernel
          have coef2p5p5p4p4p4p3 : classSum 304888344611713860501504000000 beta2 22 3 3 [5, 5, 4, 4, 4, 3] = 1365645710239968333496320000 := by
            decide +kernel
          have coef2p5p5p4p4p4p4 : classSum 304888344611713860501504000000 beta2 22 2 4 [5, 5, 4, 4, 4, 4] = 0 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 5 1 [5, 5, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 22 4 2 [5, 5, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 22 3 3 [5, 5, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 22 2 4 [5, 5, 4, 4, 4, 4]] : List ℤ).sum = -857498469220445232660480000
          refine (sumConsEq coef2p5p5p4p4p4p1 (sumConsEq coef2p5p5p4p4p4p2 (sumConsEq coef2p5p5p4p4p4p3 (sumConsEq coef2p5p5p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 9 1 [5, 5, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 8 2 [5, 5, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 7 3 [5, 5, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 6 4 [5, 5, 4, 4, 4]] : List ℤ).sum = 73745775758745824871481344000
        refine (sumConsEq coef2p5p5p4p4p1 (sumConsEq coef2p5p5p4p4p2 (sumConsEq coef2p5p5p4p4p3 (sumConsEq coef2p5p5p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 13 1 [5, 5, 4, 1], classSum 304888344611713860501504000000 beta2 24 12 2 [5, 5, 4, 2], classSum 304888344611713860501504000000 beta2 24 11 3 [5, 5, 4, 3], classSum 304888344611713860501504000000 beta2 24 10 4 [5, 5, 4, 4]] : List ℤ).sum = 83844415755659649619604275200
      refine (sumConsEq coef2p5p5p4p1 (sumConsEq coef2p5p5p4p2 (sumConsEq coef2p5p5p4p3 (sumConsEq coef2p5p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p5p5p5 : classSum 304888344611713860501504000000 beta2 25 13 5 [5, 5, 5] = 84157894208393360180143718400 := by
      have coef2p5p5p5p1 : classSum 304888344611713860501504000000 beta2 24 12 1 [5, 5, 5, 1] = 135449911234017375992156160000 := by
        decide +kernel
      have coef2p5p5p5p2 : classSum 304888344611713860501504000000 beta2 24 11 2 [5, 5, 5, 2] = 3997024191797420495558246400 := by
        decide +kernel
      have coef2p5p5p5p3 : classSum 304888344611713860501504000000 beta2 24 10 3 [5, 5, 5, 3] = -34794011137844013870573158400 := by
        have coef2p5p5p5p3p1 : classSum 304888344611713860501504000000 beta2 23 9 1 [5, 5, 5, 3, 1] = -80280206480514934333440000 := by
          decide +kernel
        have coef2p5p5p5p3p2 : classSum 304888344611713860501504000000 beta2 23 8 2 [5, 5, 5, 3, 2] = -33953445868847621992036761600 := by
          decide +kernel
        have coef2p5p5p5p3p3 : classSum 304888344611713860501504000000 beta2 23 7 3 [5, 5, 5, 3, 3] = -760285062515876944202956800 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 9 1 [5, 5, 5, 3, 1], classSum 304888344611713860501504000000 beta2 23 8 2 [5, 5, 5, 3, 2], classSum 304888344611713860501504000000 beta2 23 7 3 [5, 5, 5, 3, 3]] : List ℤ).sum = -34794011137844013870573158400
        refine (sumConsEq coef2p5p5p5p3p1 (sumConsEq coef2p5p5p5p3p2 (sumConsEq coef2p5p5p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p5p5p5p4 : classSum 304888344611713860501504000000 beta2 24 9 4 [5, 5, 5, 4] = -35547803207835752464043212800 := by
        have coef2p5p5p5p4p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [5, 5, 5, 4, 1] = -35277487023729116871652147200 := by
          decide +kernel
        have coef2p5p5p5p4p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [5, 5, 5, 4, 2] = -2892355947767374792704000000 := by
          decide +kernel
        have coef2p5p5p5p4p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [5, 5, 5, 4, 3] = 564043437531670641927782400 := by
          decide +kernel
        have coef2p5p5p5p4p4 : classSum 304888344611713860501504000000 beta2 23 5 4 [5, 5, 5, 4, 4] = 2057996326129068558385152000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [5, 5, 5, 4, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [5, 5, 5, 4, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [5, 5, 5, 4, 3], classSum 304888344611713860501504000000 beta2 23 5 4 [5, 5, 5, 4, 4]] : List ℤ).sum = -35547803207835752464043212800
        refine (sumConsEq coef2p5p5p5p4p1 (sumConsEq coef2p5p5p5p4p2 (sumConsEq coef2p5p5p5p4p3 (sumConsEq coef2p5p5p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      have coef2p5p5p5p5 : classSum 304888344611713860501504000000 beta2 24 8 5 [5, 5, 5, 5] = 15052773128258330027045683200 := by
        have coef2p5p5p5p5p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [5, 5, 5, 5, 1] = 8711095560334681728614400000 := by
          decide +kernel
        have coef2p5p5p5p5p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [5, 5, 5, 5, 2] = 12683355135847296596862566400 := by
          decide +kernel
        have coef2p5p5p5p5p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [5, 5, 5, 5, 3] = -4146481486719308502820454400 := by
          decide +kernel
        have coef2p5p5p5p5p4 : classSum 304888344611713860501504000000 beta2 23 4 4 [5, 5, 5, 5, 4] = -2195196081204339795610828800 := by
          decide +kernel
        have coef2p5p5p5p5p5 : classSum 304888344611713860501504000000 beta2 23 3 5 [5, 5, 5, 5, 5] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [5, 5, 5, 5, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [5, 5, 5, 5, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [5, 5, 5, 5, 3], classSum 304888344611713860501504000000 beta2 23 4 4 [5, 5, 5, 5, 4], classSum 304888344611713860501504000000 beta2 23 3 5 [5, 5, 5, 5, 5]] : List ℤ).sum = 15052773128258330027045683200
        refine (sumConsEq coef2p5p5p5p5p1 (sumConsEq coef2p5p5p5p5p2 (sumConsEq coef2p5p5p5p5p3 (sumConsEq coef2p5p5p5p5p4 (sumConsEq coef2p5p5p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 12 1 [5, 5, 5, 1], classSum 304888344611713860501504000000 beta2 24 11 2 [5, 5, 5, 2], classSum 304888344611713860501504000000 beta2 24 10 3 [5, 5, 5, 3], classSum 304888344611713860501504000000 beta2 24 9 4 [5, 5, 5, 4], classSum 304888344611713860501504000000 beta2 24 8 5 [5, 5, 5, 5]] : List ℤ).sum = 84157894208393360180143718400
      refine (sumConsEq coef2p5p5p5p1 (sumConsEq coef2p5p5p5p2 (sumConsEq coef2p5p5p5p3 (sumConsEq coef2p5p5p5p4 (sumConsEq coef2p5p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 17 1 [5, 5, 1], classSum 304888344611713860501504000000 beta2 25 16 2 [5, 5, 2], classSum 304888344611713860501504000000 beta2 25 15 3 [5, 5, 3], classSum 304888344611713860501504000000 beta2 25 14 4 [5, 5, 4], classSum 304888344611713860501504000000 beta2 25 13 5 [5, 5, 5]] : List ℤ).sum = 3267899504519209904779532697600
    refine (sumConsEq coef2p5p5p1 (sumConsEq coef2p5p5p2 (sumConsEq coef2p5p5p3 (sumConsEq coef2p5p5p4 (sumConsEq coef2p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 22 1 [5, 1], classSum 304888344611713860501504000000 beta2 26 21 2 [5, 2], classSum 304888344611713860501504000000 beta2 26 20 3 [5, 3], classSum 304888344611713860501504000000 beta2 26 19 4 [5, 4], classSum 304888344611713860501504000000 beta2 26 18 5 [5, 5]] : List ℤ).sum = -2808919776625241585485558579200
  refine (sumConsEq coef2p5p1 (sumConsEq coef2p5p2 (sumConsEq coef2p5p3 (sumConsEq coef2p5p4 (sumConsEq coef2p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p6 :
    classSum 304888344611713860501504000000 beta2 27 22 6 [6] = -26561986777197602754895872000000 := by
  have coef2p6p1 : classSum 304888344611713860501504000000 beta2 26 21 1 [6, 1] = -21027634633785287818383929856000 := by
    decide +kernel
  have coef2p6p2 : classSum 304888344611713860501504000000 beta2 26 20 2 [6, 2] = -535327404095044185460932096000 := by
    have coef2p6p2p1 : classSum 304888344611713860501504000000 beta2 25 19 1 [6, 2, 1] = -787399513409307478178955456000 := by
      decide +kernel
    have coef2p6p2p2 : classSum 304888344611713860501504000000 beta2 25 18 2 [6, 2, 2] = 252072109314263292718023360000 := by
      have coef2p6p2p2p1 : classSum 304888344611713860501504000000 beta2 24 17 1 [6, 2, 2, 1] = -45842016724939306848936960000 := by
        decide +kernel
      have coef2p6p2p2p2 : classSum 304888344611713860501504000000 beta2 24 16 2 [6, 2, 2, 2] = 297914126039202599566960320000 := by
        have coef2p6p2p2p2p1 : classSum 304888344611713860501504000000 beta2 23 15 1 [6, 2, 2, 2, 1] = 247634755571801992044530880000 := by
          decide +kernel
        have coef2p6p2p2p2p2 : classSum 304888344611713860501504000000 beta2 23 14 2 [6, 2, 2, 2, 2] = 50279370467400607522429440000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 15 1 [6, 2, 2, 2, 1], classSum 304888344611713860501504000000 beta2 23 14 2 [6, 2, 2, 2, 2]] : List ℤ).sum = 297914126039202599566960320000
        refine (sumConsEq coef2p6p2p2p2p1 (sumConsEq coef2p6p2p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 17 1 [6, 2, 2, 1], classSum 304888344611713860501504000000 beta2 24 16 2 [6, 2, 2, 2]] : List ℤ).sum = 252072109314263292718023360000
      refine (sumConsEq coef2p6p2p2p1 (sumConsEq coef2p6p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 19 1 [6, 2, 1], classSum 304888344611713860501504000000 beta2 25 18 2 [6, 2, 2]] : List ℤ).sum = -535327404095044185460932096000
    refine (sumConsEq coef2p6p2p1 (sumConsEq coef2p6p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef2p6p3 : classSum 304888344611713860501504000000 beta2 26 19 3 [6, 3] = -2899409798768593839416303616000 := by
    have coef2p6p3p1 : classSum 304888344611713860501504000000 beta2 25 18 1 [6, 3, 1] = -3496465532824184709709240320000 := by
      decide +kernel
    have coef2p6p3p2 : classSum 304888344611713860501504000000 beta2 25 17 2 [6, 3, 2] = 258383503313855814387677184000 := by
      have coef2p6p3p2p1 : classSum 304888344611713860501504000000 beta2 24 16 1 [6, 3, 2, 1] = 292972873307591079675072000000 := by
        decide +kernel
      have coef2p6p3p2p2 : classSum 304888344611713860501504000000 beta2 24 15 2 [6, 3, 2, 2] = -34589369993735265287394816000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 16 1 [6, 3, 2, 1], classSum 304888344611713860501504000000 beta2 24 15 2 [6, 3, 2, 2]] : List ℤ).sum = 258383503313855814387677184000
      refine (sumConsEq coef2p6p3p2p1 (sumConsEq coef2p6p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef2p6p3p3 : classSum 304888344611713860501504000000 beta2 25 16 3 [6, 3, 3] = 338672230741735055905259520000 := by
      have coef2p6p3p3p1 : classSum 304888344611713860501504000000 beta2 24 15 1 [6, 3, 3, 1] = 94685074892868630861250560000 := by
        decide +kernel
      have coef2p6p3p3p2 : classSum 304888344611713860501504000000 beta2 24 14 2 [6, 3, 3, 2] = -12761830509312042314956800000 := by
        decide +kernel
      have coef2p6p3p3p3 : classSum 304888344611713860501504000000 beta2 24 13 3 [6, 3, 3, 3] = 256748986358178467358965760000 := by
        have coef2p6p3p3p3p1 : classSum 304888344611713860501504000000 beta2 23 12 1 [6, 3, 3, 3, 1] = -33625934917845615130705920000 := by
          decide +kernel
        have coef2p6p3p3p3p2 : classSum 304888344611713860501504000000 beta2 23 11 2 [6, 3, 3, 3, 2] = 33210830539023641247744000000 := by
          decide +kernel
        have coef2p6p3p3p3p3 : classSum 304888344611713860501504000000 beta2 23 10 3 [6, 3, 3, 3, 3] = 257164090737000441241927680000 := by
          have coef2p6p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 9 1 [6, 3, 3, 3, 3, 1] = -5635385026076391505920000 := by
            decide +kernel
          have coef2p6p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 8 2 [6, 3, 3, 3, 3, 2] = 426858287250053372313600000 := by
            decide +kernel
          have coef2p6p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 7 3 [6, 3, 3, 3, 3, 3] = 256742867834776464261120000000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 9 1 [6, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 8 2 [6, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 7 3 [6, 3, 3, 3, 3, 3]] : List ℤ).sum = 257164090737000441241927680000
          refine (sumConsEq coef2p6p3p3p3p3p1 (sumConsEq coef2p6p3p3p3p3p2 (sumConsEq coef2p6p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 12 1 [6, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 11 2 [6, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 10 3 [6, 3, 3, 3, 3]] : List ℤ).sum = 256748986358178467358965760000
        refine (sumConsEq coef2p6p3p3p3p1 (sumConsEq coef2p6p3p3p3p2 (sumConsEq coef2p6p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 15 1 [6, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 14 2 [6, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 13 3 [6, 3, 3, 3]] : List ℤ).sum = 338672230741735055905259520000
      refine (sumConsEq coef2p6p3p3p1 (sumConsEq coef2p6p3p3p2 (sumConsEq coef2p6p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 18 1 [6, 3, 1], classSum 304888344611713860501504000000 beta2 25 17 2 [6, 3, 2], classSum 304888344611713860501504000000 beta2 25 16 3 [6, 3, 3]] : List ℤ).sum = -2899409798768593839416303616000
    refine (sumConsEq coef2p6p3p1 (sumConsEq coef2p6p3p2 (sumConsEq coef2p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p6p4 : classSum 304888344611713860501504000000 beta2 26 18 4 [6, 4] = -517439221789606126153887744000 := by
    have coef2p6p4p1 : classSum 304888344611713860501504000000 beta2 25 17 1 [6, 4, 1] = 35472276350125776683698176000 := by
      decide +kernel
    have coef2p6p4p2 : classSum 304888344611713860501504000000 beta2 25 16 2 [6, 4, 2] = -62308556437766348492310528000 := by
      have coef2p6p4p2p1 : classSum 304888344611713860501504000000 beta2 24 15 1 [6, 4, 2, 1] = -11450941404177120733375488000 := by
        decide +kernel
      have coef2p6p4p2p2 : classSum 304888344611713860501504000000 beta2 24 14 2 [6, 4, 2, 2] = -50857615033589227758935040000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 15 1 [6, 4, 2, 1], classSum 304888344611713860501504000000 beta2 24 14 2 [6, 4, 2, 2]] : List ℤ).sum = -62308556437766348492310528000
      refine (sumConsEq coef2p6p4p2p1 (sumConsEq coef2p6p4p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef2p6p4p3 : classSum 304888344611713860501504000000 beta2 25 15 3 [6, 4, 3] = -512774972477488098713567232000 := by
      have coef2p6p4p3p1 : classSum 304888344611713860501504000000 beta2 24 14 1 [6, 4, 3, 1] = -471001601574640610614812672000 := by
        decide +kernel
      have coef2p6p4p3p2 : classSum 304888344611713860501504000000 beta2 24 13 2 [6, 4, 3, 2] = -26460974996345145827450880000 := by
        decide +kernel
      have coef2p6p4p3p3 : classSum 304888344611713860501504000000 beta2 24 12 3 [6, 4, 3, 3] = -15312395906502342271303680000 := by
        have coef2p6p4p3p3p1 : classSum 304888344611713860501504000000 beta2 23 11 1 [6, 4, 3, 3, 1] = 7612885612071123437813760000 := by
          decide +kernel
        have coef2p6p4p3p3p2 : classSum 304888344611713860501504000000 beta2 23 10 2 [6, 4, 3, 3, 2] = 5440215101588129188085760000 := by
          decide +kernel
        have coef2p6p4p3p3p3 : classSum 304888344611713860501504000000 beta2 23 9 3 [6, 4, 3, 3, 3] = -28365496620161594897203200000 := by
          have coef2p6p4p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 8 1 [6, 4, 3, 3, 3, 1] = -1309286558365346444083200000 := by
            decide +kernel
          have coef2p6p4p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 7 2 [6, 4, 3, 3, 3, 2] = -2239014445291784621260800000 := by
            decide +kernel
          have coef2p6p4p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 6 3 [6, 4, 3, 3, 3, 3] = -24817195616504463831859200000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 8 1 [6, 4, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 7 2 [6, 4, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 6 3 [6, 4, 3, 3, 3, 3]] : List ℤ).sum = -28365496620161594897203200000
          refine (sumConsEq coef2p6p4p3p3p3p1 (sumConsEq coef2p6p4p3p3p3p2 (sumConsEq coef2p6p4p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 11 1 [6, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 10 2 [6, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 9 3 [6, 4, 3, 3, 3]] : List ℤ).sum = -15312395906502342271303680000
        refine (sumConsEq coef2p6p4p3p3p1 (sumConsEq coef2p6p4p3p3p2 (sumConsEq coef2p6p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 14 1 [6, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 13 2 [6, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 12 3 [6, 4, 3, 3]] : List ℤ).sum = -512774972477488098713567232000
      refine (sumConsEq coef2p6p4p3p1 (sumConsEq coef2p6p4p3p2 (sumConsEq coef2p6p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p6p4p4 : classSum 304888344611713860501504000000 beta2 25 14 4 [6, 4, 4] = 22172030775522544368291840000 := by
      have coef2p6p4p4p1 : classSum 304888344611713860501504000000 beta2 24 13 1 [6, 4, 4, 1] = 20494225741406673181685760000 := by
        decide +kernel
      have coef2p6p4p4p2 : classSum 304888344611713860501504000000 beta2 24 12 2 [6, 4, 4, 2] = 10766166304799015095265280000 := by
        decide +kernel
      have coef2p6p4p4p3 : classSum 304888344611713860501504000000 beta2 24 11 3 [6, 4, 4, 3] = -7162959615257607159398400000 := by
        have coef2p6p4p4p3p1 : classSum 304888344611713860501504000000 beta2 23 10 1 [6, 4, 4, 3, 1] = 601381233730900714291200000 := by
          decide +kernel
        have coef2p6p4p4p3p2 : classSum 304888344611713860501504000000 beta2 23 9 2 [6, 4, 4, 3, 2] = -10242342826799762501222400000 := by
          decide +kernel
        have coef2p6p4p4p3p3 : classSum 304888344611713860501504000000 beta2 23 8 3 [6, 4, 4, 3, 3] = 2478001977811254627532800000 := by
          have coef2p6p4p4p3p3p1 : classSum 304888344611713860501504000000 beta2 22 7 1 [6, 4, 4, 3, 3, 1] = -431297812593731026944000000 := by
            decide +kernel
          have coef2p6p4p4p3p3p2 : classSum 304888344611713860501504000000 beta2 22 6 2 [6, 4, 4, 3, 3, 2] = -70576005697155986227200000 := by
            decide +kernel
          have coef2p6p4p4p3p3p3 : classSum 304888344611713860501504000000 beta2 22 5 3 [6, 4, 4, 3, 3, 3] = 2979875796102141640704000000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 7 1 [6, 4, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 6 2 [6, 4, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 5 3 [6, 4, 4, 3, 3, 3]] : List ℤ).sum = 2478001977811254627532800000
          refine (sumConsEq coef2p6p4p4p3p3p1 (sumConsEq coef2p6p4p4p3p3p2 (sumConsEq coef2p6p4p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 10 1 [6, 4, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 9 2 [6, 4, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 8 3 [6, 4, 4, 3, 3]] : List ℤ).sum = -7162959615257607159398400000
        refine (sumConsEq coef2p6p4p4p3p1 (sumConsEq coef2p6p4p4p3p2 (sumConsEq coef2p6p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p6p4p4p4 : classSum 304888344611713860501504000000 beta2 24 10 4 [6, 4, 4, 4] = -1925401655425536749260800000 := by
        have coef2p6p4p4p4p1 : classSum 304888344611713860501504000000 beta2 23 9 1 [6, 4, 4, 4, 1] = 0 := by
          decide +kernel
        have coef2p6p4p4p4p2 : classSum 304888344611713860501504000000 beta2 23 8 2 [6, 4, 4, 4, 2] = 3599376290554955297587200000 := by
          decide +kernel
        have coef2p6p4p4p4p3 : classSum 304888344611713860501504000000 beta2 23 7 3 [6, 4, 4, 4, 3] = -3440580277736354328576000000 := by
          decide +kernel
        have coef2p6p4p4p4p4 : classSum 304888344611713860501504000000 beta2 23 6 4 [6, 4, 4, 4, 4] = -2084197668244137718272000000 := by
          have coef2p6p4p4p4p4p1 : classSum 304888344611713860501504000000 beta2 22 5 1 [6, 4, 4, 4, 4, 1] = 0 := by
            decide +kernel
          have coef2p6p4p4p4p4p2 : classSum 304888344611713860501504000000 beta2 22 4 2 [6, 4, 4, 4, 4, 2] = 893227572104630450688000000 := by
            decide +kernel
          have coef2p6p4p4p4p4p3 : classSum 304888344611713860501504000000 beta2 22 3 3 [6, 4, 4, 4, 4, 3] = -2977425240348768168960000000 := by
            decide +kernel
          have coef2p6p4p4p4p4p4 : classSum 304888344611713860501504000000 beta2 22 2 4 [6, 4, 4, 4, 4, 4] = 0 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 5 1 [6, 4, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 22 4 2 [6, 4, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 22 3 3 [6, 4, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 22 2 4 [6, 4, 4, 4, 4, 4]] : List ℤ).sum = -2084197668244137718272000000
          refine (sumConsEq coef2p6p4p4p4p4p1 (sumConsEq coef2p6p4p4p4p4p2 (sumConsEq coef2p6p4p4p4p4p3 (sumConsEq coef2p6p4p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 9 1 [6, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 8 2 [6, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 7 3 [6, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 6 4 [6, 4, 4, 4, 4]] : List ℤ).sum = -1925401655425536749260800000
        refine (sumConsEq coef2p6p4p4p4p1 (sumConsEq coef2p6p4p4p4p2 (sumConsEq coef2p6p4p4p4p3 (sumConsEq coef2p6p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 13 1 [6, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 12 2 [6, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 11 3 [6, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 10 4 [6, 4, 4, 4]] : List ℤ).sum = 22172030775522544368291840000
      refine (sumConsEq coef2p6p4p4p1 (sumConsEq coef2p6p4p4p2 (sumConsEq coef2p6p4p4p3 (sumConsEq coef2p6p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 17 1 [6, 4, 1], classSum 304888344611713860501504000000 beta2 25 16 2 [6, 4, 2], classSum 304888344611713860501504000000 beta2 25 15 3 [6, 4, 3], classSum 304888344611713860501504000000 beta2 25 14 4 [6, 4, 4]] : List ℤ).sum = -517439221789606126153887744000
    refine (sumConsEq coef2p6p4p1 (sumConsEq coef2p6p4p2 (sumConsEq coef2p6p4p3 (sumConsEq coef2p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p6p5 : classSum 304888344611713860501504000000 beta2 26 17 5 [6, 5] = -1883676415097321158643417088000 := by
    have coef2p6p5p1 : classSum 304888344611713860501504000000 beta2 25 16 1 [6, 5, 1] = -2241716503258264513851482112000 := by
      decide +kernel
    have coef2p6p5p2 : classSum 304888344611713860501504000000 beta2 25 15 2 [6, 5, 2] = 252182905696606963229319168000 := by
      decide +kernel
    have coef2p6p5p3 : classSum 304888344611713860501504000000 beta2 25 14 3 [6, 5, 3] = 173895678288083775546851328000 := by
      have coef2p6p5p3p1 : classSum 304888344611713860501504000000 beta2 24 13 1 [6, 5, 3, 1] = 44283208417032269782056960000 := by
        decide +kernel
      have coef2p6p5p3p2 : classSum 304888344611713860501504000000 beta2 24 12 2 [6, 5, 3, 2] = 135956991390612135756300288000 := by
        decide +kernel
      have coef2p6p5p3p3 : classSum 304888344611713860501504000000 beta2 24 11 3 [6, 5, 3, 3] = -6344521519560629991505920000 := by
        have coef2p6p5p3p3p1 : classSum 304888344611713860501504000000 beta2 23 10 1 [6, 5, 3, 3, 1] = -25170017557742756391813120000 := by
          decide +kernel
        have coef2p6p5p3p3p2 : classSum 304888344611713860501504000000 beta2 23 9 2 [6, 5, 3, 3, 2] = 5576027235302709252587520000 := by
          decide +kernel
        have coef2p6p5p3p3p3 : classSum 304888344611713860501504000000 beta2 23 8 3 [6, 5, 3, 3, 3] = 13249468802879417147719680000 := by
          have coef2p6p5p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 7 1 [6, 5, 3, 3, 3, 1] = 7231165265207863714775040000 := by
            decide +kernel
          have coef2p6p5p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 6 2 [6, 5, 3, 3, 3, 2] = -522785227386340638720000000 := by
            decide +kernel
          have coef2p6p5p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 5 3 [6, 5, 3, 3, 3, 3] = 6541088765057894071664640000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 7 1 [6, 5, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 6 2 [6, 5, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 5 3 [6, 5, 3, 3, 3, 3]] : List ℤ).sum = 13249468802879417147719680000
          refine (sumConsEq coef2p6p5p3p3p3p1 (sumConsEq coef2p6p5p3p3p3p2 (sumConsEq coef2p6p5p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 10 1 [6, 5, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 9 2 [6, 5, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 8 3 [6, 5, 3, 3, 3]] : List ℤ).sum = -6344521519560629991505920000
        refine (sumConsEq coef2p6p5p3p3p1 (sumConsEq coef2p6p5p3p3p2 (sumConsEq coef2p6p5p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 13 1 [6, 5, 3, 1], classSum 304888344611713860501504000000 beta2 24 12 2 [6, 5, 3, 2], classSum 304888344611713860501504000000 beta2 24 11 3 [6, 5, 3, 3]] : List ℤ).sum = 173895678288083775546851328000
      refine (sumConsEq coef2p6p5p3p1 (sumConsEq coef2p6p5p3p2 (sumConsEq coef2p6p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p6p5p4 : classSum 304888344611713860501504000000 beta2 25 13 4 [6, 5, 4] = -29556021311585547215044608000 := by
      have coef2p6p5p4p1 : classSum 304888344611713860501504000000 beta2 24 12 1 [6, 5, 4, 1] = -30690194526949724188950528000 := by
        decide +kernel
      have coef2p6p5p4p2 : classSum 304888344611713860501504000000 beta2 24 11 2 [6, 5, 4, 2] = -1813484074010183616577536000 := by
        decide +kernel
      have coef2p6p5p4p3 : classSum 304888344611713860501504000000 beta2 24 10 3 [6, 5, 4, 3] = -4172453456815861905752064000 := by
        have coef2p6p5p4p3p1 : classSum 304888344611713860501504000000 beta2 23 9 1 [6, 5, 4, 3, 1] = 2789365390882167878516736000 := by
          decide +kernel
        have coef2p6p5p4p3p2 : classSum 304888344611713860501504000000 beta2 23 8 2 [6, 5, 4, 3, 2] = -2219111264849147509800960000 := by
          decide +kernel
        have coef2p6p5p4p3p3 : classSum 304888344611713860501504000000 beta2 23 7 3 [6, 5, 4, 3, 3] = -4742707582848882274467840000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 9 1 [6, 5, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 8 2 [6, 5, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 7 3 [6, 5, 4, 3, 3]] : List ℤ).sum = -4172453456815861905752064000
        refine (sumConsEq coef2p6p5p4p3p1 (sumConsEq coef2p6p5p4p3p2 (sumConsEq coef2p6p5p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p6p5p4p4 : classSum 304888344611713860501504000000 beta2 24 9 4 [6, 5, 4, 4] = 7120110746190222496235520000 := by
        have coef2p6p5p4p4p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [6, 5, 4, 4, 1] = 2127866571769252984750080000 := by
          decide +kernel
        have coef2p6p5p4p4p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [6, 5, 4, 4, 2] = 4780516157329501552803840000 := by
          decide +kernel
        have coef2p6p5p4p4p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [6, 5, 4, 4, 3] = 211728017091467958681600000 := by
          decide +kernel
        have coef2p6p5p4p4p4 : classSum 304888344611713860501504000000 beta2 23 5 4 [6, 5, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [6, 5, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [6, 5, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [6, 5, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 5 4 [6, 5, 4, 4, 4]] : List ℤ).sum = 7120110746190222496235520000
        refine (sumConsEq coef2p6p5p4p4p1 (sumConsEq coef2p6p5p4p4p2 (sumConsEq coef2p6p5p4p4p3 (sumConsEq coef2p6p5p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 12 1 [6, 5, 4, 1], classSum 304888344611713860501504000000 beta2 24 11 2 [6, 5, 4, 2], classSum 304888344611713860501504000000 beta2 24 10 3 [6, 5, 4, 3], classSum 304888344611713860501504000000 beta2 24 9 4 [6, 5, 4, 4]] : List ℤ).sum = -29556021311585547215044608000
      refine (sumConsEq coef2p6p5p4p1 (sumConsEq coef2p6p5p4p2 (sumConsEq coef2p6p5p4p3 (sumConsEq coef2p6p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p6p5p5 : classSum 304888344611713860501504000000 beta2 25 12 5 [6, 5, 5] = -38482474512161836353060864000 := by
      have coef2p6p5p5p1 : classSum 304888344611713860501504000000 beta2 24 11 1 [6, 5, 5, 1] = -44542640076916351012651008000 := by
        decide +kernel
      have coef2p6p5p5p2 : classSum 304888344611713860501504000000 beta2 24 10 2 [6, 5, 5, 2] = -927788810132636539895808000 := by
        decide +kernel
      have coef2p6p5p5p3 : classSum 304888344611713860501504000000 beta2 24 9 3 [6, 5, 5, 3] = 1018736635886979535798272000 := by
        have coef2p6p5p5p3p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [6, 5, 5, 3, 1] = -504982523303737931612160000 := by
          decide +kernel
        have coef2p6p5p5p3p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [6, 5, 5, 3, 2] = -734713023118274091859968000 := by
          decide +kernel
        have coef2p6p5p5p3p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [6, 5, 5, 3, 3] = 2258432182308991559270400000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [6, 5, 5, 3, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [6, 5, 5, 3, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [6, 5, 5, 3, 3]] : List ℤ).sum = 1018736635886979535798272000
        refine (sumConsEq coef2p6p5p5p3p1 (sumConsEq coef2p6p5p5p3p2 (sumConsEq coef2p6p5p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p6p5p5p4 : classSum 304888344611713860501504000000 beta2 24 8 4 [6, 5, 5, 4] = 481227535989322174660608000 := by
        have coef2p6p5p5p4p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [6, 5, 5, 4, 1] = -2017163065689999737782272000 := by
          decide +kernel
        have coef2p6p5p5p4p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [6, 5, 5, 4, 2] = 2938079117172603706638336000 := by
          decide +kernel
        have coef2p6p5p5p4p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [6, 5, 5, 4, 3] = -471447718057001987997696000 := by
          decide +kernel
        have coef2p6p5p5p4p4 : classSum 304888344611713860501504000000 beta2 23 4 4 [6, 5, 5, 4, 4] = 31759202563720193802240000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [6, 5, 5, 4, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [6, 5, 5, 4, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [6, 5, 5, 4, 3], classSum 304888344611713860501504000000 beta2 23 4 4 [6, 5, 5, 4, 4]] : List ℤ).sum = 481227535989322174660608000
        refine (sumConsEq coef2p6p5p5p4p1 (sumConsEq coef2p6p5p5p4p2 (sumConsEq coef2p6p5p5p4p3 (sumConsEq coef2p6p5p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      have coef2p6p5p5p5 : classSum 304888344611713860501504000000 beta2 24 7 5 [6, 5, 5, 5] = 5487990203010849489027072000 := by
        have coef2p6p5p5p5p1 : classSum 304888344611713860501504000000 beta2 23 6 1 [6, 5, 5, 5, 1] = 2934550316887745907326976000 := by
          decide +kernel
        have coef2p6p5p5p5p2 : classSum 304888344611713860501504000000 beta2 23 5 2 [6, 5, 5, 5, 2] = 1791219024593818930446336000 := by
          decide +kernel
        have coef2p6p5p5p5p3 : classSum 304888344611713860501504000000 beta2 23 4 3 [6, 5, 5, 5, 3] = 1219553378446855442006016000 := by
          decide +kernel
        have coef2p6p5p5p5p4 : classSum 304888344611713860501504000000 beta2 23 3 4 [6, 5, 5, 5, 4] = -457332516917570790752256000 := by
          decide +kernel
        have coef2p6p5p5p5p5 : classSum 304888344611713860501504000000 beta2 23 2 5 [6, 5, 5, 5, 5] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 6 1 [6, 5, 5, 5, 1], classSum 304888344611713860501504000000 beta2 23 5 2 [6, 5, 5, 5, 2], classSum 304888344611713860501504000000 beta2 23 4 3 [6, 5, 5, 5, 3], classSum 304888344611713860501504000000 beta2 23 3 4 [6, 5, 5, 5, 4], classSum 304888344611713860501504000000 beta2 23 2 5 [6, 5, 5, 5, 5]] : List ℤ).sum = 5487990203010849489027072000
        refine (sumConsEq coef2p6p5p5p5p1 (sumConsEq coef2p6p5p5p5p2 (sumConsEq coef2p6p5p5p5p3 (sumConsEq coef2p6p5p5p5p4 (sumConsEq coef2p6p5p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 11 1 [6, 5, 5, 1], classSum 304888344611713860501504000000 beta2 24 10 2 [6, 5, 5, 2], classSum 304888344611713860501504000000 beta2 24 9 3 [6, 5, 5, 3], classSum 304888344611713860501504000000 beta2 24 8 4 [6, 5, 5, 4], classSum 304888344611713860501504000000 beta2 24 7 5 [6, 5, 5, 5]] : List ℤ).sum = -38482474512161836353060864000
      refine (sumConsEq coef2p6p5p5p1 (sumConsEq coef2p6p5p5p2 (sumConsEq coef2p6p5p5p3 (sumConsEq coef2p6p5p5p4 (sumConsEq coef2p6p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 16 1 [6, 5, 1], classSum 304888344611713860501504000000 beta2 25 15 2 [6, 5, 2], classSum 304888344611713860501504000000 beta2 25 14 3 [6, 5, 3], classSum 304888344611713860501504000000 beta2 25 13 4 [6, 5, 4], classSum 304888344611713860501504000000 beta2 25 12 5 [6, 5, 5]] : List ℤ).sum = -1883676415097321158643417088000
    refine (sumConsEq coef2p6p5p1 (sumConsEq coef2p6p5p2 (sumConsEq coef2p6p5p3 (sumConsEq coef2p6p5p4 (sumConsEq coef2p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p6p6 : classSum 304888344611713860501504000000 beta2 26 16 6 [6, 6] = 301500696338250373162598400000 := by
    have coef2p6p6p1 : classSum 304888344611713860501504000000 beta2 25 15 1 [6, 6, 1] = 704375062762227147393822720000 := by
      decide +kernel
    have coef2p6p6p2 : classSum 304888344611713860501504000000 beta2 25 14 2 [6, 6, 2] = -381674989799104506047262720000 := by
      decide +kernel
    have coef2p6p6p3 : classSum 304888344611713860501504000000 beta2 25 13 3 [6, 6, 3] = -19590243694977111697981440000 := by
      have coef2p6p6p3p1 : classSum 304888344611713860501504000000 beta2 24 12 1 [6, 6, 3, 1] = -30804945261997660023029760000 := by
        decide +kernel
      have coef2p6p6p3p2 : classSum 304888344611713860501504000000 beta2 24 11 2 [6, 6, 3, 2] = 16382259277992063425249280000 := by
        decide +kernel
      have coef2p6p6p3p3 : classSum 304888344611713860501504000000 beta2 24 10 3 [6, 6, 3, 3] = -5167557710971515100200960000 := by
        have coef2p6p6p3p3p1 : classSum 304888344611713860501504000000 beta2 23 9 1 [6, 6, 3, 3, 1] = 11012645076635727668183040000 := by
          decide +kernel
        have coef2p6p6p3p3p2 : classSum 304888344611713860501504000000 beta2 23 8 2 [6, 6, 3, 3, 2] = 5881333808096332185600000000 := by
          decide +kernel
        have coef2p6p6p3p3p3 : classSum 304888344611713860501504000000 beta2 23 7 3 [6, 6, 3, 3, 3] = -22061536595703574953984000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 9 1 [6, 6, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 8 2 [6, 6, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 7 3 [6, 6, 3, 3, 3]] : List ℤ).sum = -5167557710971515100200960000
        refine (sumConsEq coef2p6p6p3p3p1 (sumConsEq coef2p6p6p3p3p2 (sumConsEq coef2p6p6p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 12 1 [6, 6, 3, 1], classSum 304888344611713860501504000000 beta2 24 11 2 [6, 6, 3, 2], classSum 304888344611713860501504000000 beta2 24 10 3 [6, 6, 3, 3]] : List ℤ).sum = -19590243694977111697981440000
      refine (sumConsEq coef2p6p6p3p1 (sumConsEq coef2p6p6p3p2 (sumConsEq coef2p6p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p6p6p4 : classSum 304888344611713860501504000000 beta2 25 12 4 [6, 6, 4] = -46326090139613189359534080000 := by
      have coef2p6p6p4p1 : classSum 304888344611713860501504000000 beta2 24 11 1 [6, 6, 4, 1] = -45716261171867023004467200000 := by
        decide +kernel
      have coef2p6p6p4p2 : classSum 304888344611713860501504000000 beta2 24 10 2 [6, 6, 4, 2] = 7699842221559718097387520000 := by
        decide +kernel
      have coef2p6p6p4p3 : classSum 304888344611713860501504000000 beta2 24 9 3 [6, 6, 4, 3] = -3122334770564919464755200000 := by
        have coef2p6p6p4p3p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [6, 6, 4, 3, 1] = -400257439717667051520000000 := by
          decide +kernel
        have coef2p6p6p4p3p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [6, 6, 4, 3, 2] = -8054486650187926928179200000 := by
          decide +kernel
        have coef2p6p6p4p3p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [6, 6, 4, 3, 3] = 5332409319340674514944000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [6, 6, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [6, 6, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [6, 6, 4, 3, 3]] : List ℤ).sum = -3122334770564919464755200000
        refine (sumConsEq coef2p6p6p4p3p1 (sumConsEq coef2p6p6p4p3p2 (sumConsEq coef2p6p6p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p6p6p4p4 : classSum 304888344611713860501504000000 beta2 24 8 4 [6, 6, 4, 4] = -5187336418740964987699200000 := by
        have coef2p6p6p4p4p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [6, 6, 4, 4, 1] = -176440014242889965568000000 := by
          decide +kernel
        have coef2p6p6p4p4p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [6, 6, 4, 4, 2] = -176440014242889965568000000 := by
          decide +kernel
        have coef2p6p6p4p4p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [6, 6, 4, 4, 3] = -1658536133883165676339200000 := by
          decide +kernel
        have coef2p6p6p4p4p4 : classSum 304888344611713860501504000000 beta2 23 4 4 [6, 6, 4, 4, 4] = -3175920256372019380224000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [6, 6, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [6, 6, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [6, 6, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 4 4 [6, 6, 4, 4, 4]] : List ℤ).sum = -5187336418740964987699200000
        refine (sumConsEq coef2p6p6p4p4p1 (sumConsEq coef2p6p6p4p4p2 (sumConsEq coef2p6p6p4p4p3 (sumConsEq coef2p6p6p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 11 1 [6, 6, 4, 1], classSum 304888344611713860501504000000 beta2 24 10 2 [6, 6, 4, 2], classSum 304888344611713860501504000000 beta2 24 9 3 [6, 6, 4, 3], classSum 304888344611713860501504000000 beta2 24 8 4 [6, 6, 4, 4]] : List ℤ).sum = -46326090139613189359534080000
      refine (sumConsEq coef2p6p6p4p1 (sumConsEq coef2p6p6p4p2 (sumConsEq coef2p6p6p4p3 (sumConsEq coef2p6p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p6p6p5 : classSum 304888344611713860501504000000 beta2 25 11 5 [6, 6, 5] = 44716957209718032873553920000 := by
      have coef2p6p6p5p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [6, 6, 5, 1] = 26757716293315072911605760000 := by
        decide +kernel
      have coef2p6p6p5p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [6, 6, 5, 2] = 10537781828426468254679040000 := by
        decide +kernel
      have coef2p6p6p5p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [6, 6, 5, 3] = 3949119607676417184890880000 := by
        have coef2p6p6p5p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [6, 6, 5, 3, 1] = 2783047157991184390225920000 := by
          decide +kernel
        have coef2p6p6p5p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [6, 6, 5, 3, 2] = -891610205307403959336960000 := by
          decide +kernel
        have coef2p6p6p5p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [6, 6, 5, 3, 3] = 2057682654992636754001920000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [6, 6, 5, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [6, 6, 5, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [6, 6, 5, 3, 3]] : List ℤ).sum = 3949119607676417184890880000
        refine (sumConsEq coef2p6p6p5p3p1 (sumConsEq coef2p6p6p5p3p2 (sumConsEq coef2p6p6p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p6p6p5p4 : classSum 304888344611713860501504000000 beta2 24 7 4 [6, 6, 5, 4] = 762220861529284651253760000 := by
        have coef2p6p6p5p4p1 : classSum 304888344611713860501504000000 beta2 23 6 1 [6, 6, 5, 4, 1] = 1482096119640275710771200000 := by
          decide +kernel
        have coef2p6p6p5p4p2 : classSum 304888344611713860501504000000 beta2 23 5 2 [6, 6, 5, 4, 2] = -861027269505303031971840000 := by
          decide +kernel
        have coef2p6p6p5p4p3 : classSum 304888344611713860501504000000 beta2 23 4 3 [6, 6, 5, 4, 3] = -282304022788623944908800000 := by
          decide +kernel
        have coef2p6p6p5p4p4 : classSum 304888344611713860501504000000 beta2 23 3 4 [6, 6, 5, 4, 4] = 423456034182935917363200000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 6 1 [6, 6, 5, 4, 1], classSum 304888344611713860501504000000 beta2 23 5 2 [6, 6, 5, 4, 2], classSum 304888344611713860501504000000 beta2 23 4 3 [6, 6, 5, 4, 3], classSum 304888344611713860501504000000 beta2 23 3 4 [6, 6, 5, 4, 4]] : List ℤ).sum = 762220861529284651253760000
        refine (sumConsEq coef2p6p6p5p4p1 (sumConsEq coef2p6p6p5p4p2 (sumConsEq coef2p6p6p5p4p3 (sumConsEq coef2p6p6p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      have coef2p6p6p5p5 : classSum 304888344611713860501504000000 beta2 24 6 5 [6, 6, 5, 5] = 2710118618770789871124480000 := by
        have coef2p6p6p5p5p1 : classSum 304888344611713860501504000000 beta2 23 5 1 [6, 6, 5, 5, 1] = 1053935018410862727659520000 := by
          decide +kernel
        have coef2p6p6p5p5p2 : classSum 304888344611713860501504000000 beta2 23 4 2 [6, 6, 5, 5, 2] = 1298598504827670146580480000 := by
          decide +kernel
        have coef2p6p6p5p5p3 : classSum 304888344611713860501504000000 beta2 23 3 3 [6, 6, 5, 5, 3] = 526967509205431363829760000 := by
          decide +kernel
        have coef2p6p6p5p5p4 : classSum 304888344611713860501504000000 beta2 23 2 4 [6, 6, 5, 5, 4] = -169382413673174366945280000 := by
          decide +kernel
        have coef2p6p6p5p5p5 : classSum 304888344611713860501504000000 beta2 23 1 5 [6, 6, 5, 5, 5] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 5 1 [6, 6, 5, 5, 1], classSum 304888344611713860501504000000 beta2 23 4 2 [6, 6, 5, 5, 2], classSum 304888344611713860501504000000 beta2 23 3 3 [6, 6, 5, 5, 3], classSum 304888344611713860501504000000 beta2 23 2 4 [6, 6, 5, 5, 4], classSum 304888344611713860501504000000 beta2 23 1 5 [6, 6, 5, 5, 5]] : List ℤ).sum = 2710118618770789871124480000
        refine (sumConsEq coef2p6p6p5p5p1 (sumConsEq coef2p6p6p5p5p2 (sumConsEq coef2p6p6p5p5p3 (sumConsEq coef2p6p6p5p5p4 (sumConsEq coef2p6p6p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [6, 6, 5, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [6, 6, 5, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [6, 6, 5, 3], classSum 304888344611713860501504000000 beta2 24 7 4 [6, 6, 5, 4], classSum 304888344611713860501504000000 beta2 24 6 5 [6, 6, 5, 5]] : List ℤ).sum = 44716957209718032873553920000
      refine (sumConsEq coef2p6p6p5p1 (sumConsEq coef2p6p6p5p2 (sumConsEq coef2p6p6p5p3 (sumConsEq coef2p6p6p5p4 (sumConsEq coef2p6p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p6p6p6 : classSum 304888344611713860501504000000 beta2 25 10 6 [6, 6, 6] = 0 := by
      have coef2p6p6p6p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [6, 6, 6, 1] = 0 := by
        decide +kernel
      have coef2p6p6p6p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [6, 6, 6, 2] = 0 := by
        decide +kernel
      have coef2p6p6p6p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [6, 6, 6, 3] = 0 := by
        decide +kernel
      have coef2p6p6p6p4 : classSum 304888344611713860501504000000 beta2 24 6 4 [6, 6, 6, 4] = 0 := by
        have coef2p6p6p6p4p1 : classSum 304888344611713860501504000000 beta2 23 5 1 [6, 6, 6, 4, 1] = 0 := by
          decide +kernel
        have coef2p6p6p6p4p2 : classSum 304888344611713860501504000000 beta2 23 4 2 [6, 6, 6, 4, 2] = 0 := by
          decide +kernel
        have coef2p6p6p6p4p3 : classSum 304888344611713860501504000000 beta2 23 3 3 [6, 6, 6, 4, 3] = 0 := by
          decide +kernel
        have coef2p6p6p6p4p4 : classSum 304888344611713860501504000000 beta2 23 2 4 [6, 6, 6, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 5 1 [6, 6, 6, 4, 1], classSum 304888344611713860501504000000 beta2 23 4 2 [6, 6, 6, 4, 2], classSum 304888344611713860501504000000 beta2 23 3 3 [6, 6, 6, 4, 3], classSum 304888344611713860501504000000 beta2 23 2 4 [6, 6, 6, 4, 4]] : List ℤ).sum = 0
        refine (sumConsEq coef2p6p6p6p4p1 (sumConsEq coef2p6p6p6p4p2 (sumConsEq coef2p6p6p6p4p3 (sumConsEq coef2p6p6p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      have coef2p6p6p6p5 : classSum 304888344611713860501504000000 beta2 24 5 5 [6, 6, 6, 5] = 0 := by
        decide +kernel
      have coef2p6p6p6p6 : classSum 304888344611713860501504000000 beta2 24 4 6 [6, 6, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [6, 6, 6, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [6, 6, 6, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [6, 6, 6, 3], classSum 304888344611713860501504000000 beta2 24 6 4 [6, 6, 6, 4], classSum 304888344611713860501504000000 beta2 24 5 5 [6, 6, 6, 5], classSum 304888344611713860501504000000 beta2 24 4 6 [6, 6, 6, 6]] : List ℤ).sum = 0
      refine (sumConsEq coef2p6p6p6p1 (sumConsEq coef2p6p6p6p2 (sumConsEq coef2p6p6p6p3 (sumConsEq coef2p6p6p6p4 (sumConsEq coef2p6p6p6p5 (sumConsEq coef2p6p6p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 15 1 [6, 6, 1], classSum 304888344611713860501504000000 beta2 25 14 2 [6, 6, 2], classSum 304888344611713860501504000000 beta2 25 13 3 [6, 6, 3], classSum 304888344611713860501504000000 beta2 25 12 4 [6, 6, 4], classSum 304888344611713860501504000000 beta2 25 11 5 [6, 6, 5], classSum 304888344611713860501504000000 beta2 25 10 6 [6, 6, 6]] : List ℤ).sum = 301500696338250373162598400000
    refine (sumConsEq coef2p6p6p1 (sumConsEq coef2p6p6p2 (sumConsEq coef2p6p6p3 (sumConsEq coef2p6p6p4 (sumConsEq coef2p6p6p5 (sumConsEq coef2p6p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 21 1 [6, 1], classSum 304888344611713860501504000000 beta2 26 20 2 [6, 2], classSum 304888344611713860501504000000 beta2 26 19 3 [6, 3], classSum 304888344611713860501504000000 beta2 26 18 4 [6, 4], classSum 304888344611713860501504000000 beta2 26 17 5 [6, 5], classSum 304888344611713860501504000000 beta2 26 16 6 [6, 6]] : List ℤ).sum = -26561986777197602754895872000000
  refine (sumConsEq coef2p6p1 (sumConsEq coef2p6p2 (sumConsEq coef2p6p3 (sumConsEq coef2p6p4 (sumConsEq coef2p6p5 (sumConsEq coef2p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p7 :
    classSum 304888344611713860501504000000 beta2 27 21 7 [7] = 17296760143686968620823347200000 := by
  have coef2p7p1 : classSum 304888344611713860501504000000 beta2 26 20 1 [7, 1] = 40791923054759495606081930035200 := by
    decide +kernel
  have coef2p7p2 : classSum 304888344611713860501504000000 beta2 26 19 2 [7, 2] = -22716252937681505275325091840000 := by
    have coef2p7p2p1 : classSum 304888344611713860501504000000 beta2 25 18 1 [7, 2, 1] = -25208576774297374152353218560000 := by
      decide +kernel
    have coef2p7p2p2 : classSum 304888344611713860501504000000 beta2 25 17 2 [7, 2, 2] = 2492323836615868877028126720000 := by
      have coef2p7p2p2p1 : classSum 304888344611713860501504000000 beta2 24 16 1 [7, 2, 2, 1] = 2758080905778038473591934976000 := by
        decide +kernel
      have coef2p7p2p2p2 : classSum 304888344611713860501504000000 beta2 24 15 2 [7, 2, 2, 2] = -265757069162169596563808256000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 16 1 [7, 2, 2, 1], classSum 304888344611713860501504000000 beta2 24 15 2 [7, 2, 2, 2]] : List ℤ).sum = 2492323836615868877028126720000
      refine (sumConsEq coef2p7p2p2p1 (sumConsEq coef2p7p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 18 1 [7, 2, 1], classSum 304888344611713860501504000000 beta2 25 17 2 [7, 2, 2]] : List ℤ).sum = -22716252937681505275325091840000
    refine (sumConsEq coef2p7p2p1 (sumConsEq coef2p7p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef2p7p3 : classSum 304888344611713860501504000000 beta2 26 18 3 [7, 3] = -850690068072233351397507072000 := by
    have coef2p7p3p1 : classSum 304888344611713860501504000000 beta2 25 17 1 [7, 3, 1] = -214067507387316145481318400000 := by
      decide +kernel
    have coef2p7p3p2 : classSum 304888344611713860501504000000 beta2 25 16 2 [7, 3, 2] = 31986924187746463792496640000 := by
      have coef2p7p3p2p1 : classSum 304888344611713860501504000000 beta2 24 15 1 [7, 3, 2, 1] = 289499151517589472915456000000 := by
        decide +kernel
      have coef2p7p3p2p2 : classSum 304888344611713860501504000000 beta2 24 14 2 [7, 3, 2, 2] = -257512227329843009122959360000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 15 1 [7, 3, 2, 1], classSum 304888344611713860501504000000 beta2 24 14 2 [7, 3, 2, 2]] : List ℤ).sum = 31986924187746463792496640000
      refine (sumConsEq coef2p7p3p2p1 (sumConsEq coef2p7p3p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    have coef2p7p3p3 : classSum 304888344611713860501504000000 beta2 25 15 3 [7, 3, 3] = -668609484872663669708685312000 := by
      have coef2p7p3p3p1 : classSum 304888344611713860501504000000 beta2 24 14 1 [7, 3, 3, 1] = -679599500817313960060649472000 := by
        decide +kernel
      have coef2p7p3p3p2 : classSum 304888344611713860501504000000 beta2 24 13 2 [7, 3, 3, 2] = 25890888597239245243023360000 := by
        decide +kernel
      have coef2p7p3p3p3 : classSum 304888344611713860501504000000 beta2 24 12 3 [7, 3, 3, 3] = -14900872652588954891059200000 := by
        have coef2p7p3p3p3p1 : classSum 304888344611713860501504000000 beta2 23 11 1 [7, 3, 3, 3, 1] = -11970827416652765242982400000 := by
          decide +kernel
        have coef2p7p3p3p3p2 : classSum 304888344611713860501504000000 beta2 23 10 2 [7, 3, 3, 3, 2] = -1456703694310082022604800000 := by
          decide +kernel
        have coef2p7p3p3p3p3 : classSum 304888344611713860501504000000 beta2 23 9 3 [7, 3, 3, 3, 3] = -1473341541626107625472000000 := by
          have coef2p7p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 8 1 [7, 3, 3, 3, 3, 1] = 1289018258081360142336000000 := by
            decide +kernel
          have coef2p7p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 7 2 [7, 3, 3, 3, 3, 2] = -1069531444361221890048000000 := by
            decide +kernel
          have coef2p7p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 6 3 [7, 3, 3, 3, 3, 3] = -1692828355346245877760000000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 8 1 [7, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 7 2 [7, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 6 3 [7, 3, 3, 3, 3, 3]] : List ℤ).sum = -1473341541626107625472000000
          refine (sumConsEq coef2p7p3p3p3p3p1 (sumConsEq coef2p7p3p3p3p3p2 (sumConsEq coef2p7p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 11 1 [7, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 10 2 [7, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 9 3 [7, 3, 3, 3, 3]] : List ℤ).sum = -14900872652588954891059200000
        refine (sumConsEq coef2p7p3p3p3p1 (sumConsEq coef2p7p3p3p3p2 (sumConsEq coef2p7p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 14 1 [7, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 13 2 [7, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 12 3 [7, 3, 3, 3]] : List ℤ).sum = -668609484872663669708685312000
      refine (sumConsEq coef2p7p3p3p1 (sumConsEq coef2p7p3p3p2 (sumConsEq coef2p7p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 17 1 [7, 3, 1], classSum 304888344611713860501504000000 beta2 25 16 2 [7, 3, 2], classSum 304888344611713860501504000000 beta2 25 15 3 [7, 3, 3]] : List ℤ).sum = -850690068072233351397507072000
    refine (sumConsEq coef2p7p3p1 (sumConsEq coef2p7p3p2 (sumConsEq coef2p7p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p7p4 : classSum 304888344611713860501504000000 beta2 26 17 4 [7, 4] = 1664163882908886945890304000 := by
    have coef2p7p4p1 : classSum 304888344611713860501504000000 beta2 25 16 1 [7, 4, 1] = -51066706581552526271447040000 := by
      decide +kernel
    have coef2p7p4p2 : classSum 304888344611713860501504000000 beta2 25 15 2 [7, 4, 2] = -86276940714434751849824256000 := by
      decide +kernel
    have coef2p7p4p3 : classSum 304888344611713860501504000000 beta2 25 14 3 [7, 4, 3] = 152927415959680958579343360000 := by
      have coef2p7p4p3p1 : classSum 304888344611713860501504000000 beta2 24 13 1 [7, 4, 3, 1] = 140276821397737475830579200000 := by
        decide +kernel
      have coef2p7p4p3p2 : classSum 304888344611713860501504000000 beta2 24 12 2 [7, 4, 3, 2] = -6699709950349154803384320000 := by
        decide +kernel
      have coef2p7p4p3p3 : classSum 304888344611713860501504000000 beta2 24 11 3 [7, 4, 3, 3] = 19350304512292637552148480000 := by
        have coef2p7p4p3p3p1 : classSum 304888344611713860501504000000 beta2 23 10 1 [7, 4, 3, 3, 1] = -1679104677342476312248320000 := by
          decide +kernel
        have coef2p7p4p3p3p2 : classSum 304888344611713860501504000000 beta2 23 9 2 [7, 4, 3, 3, 2] = 1666938039323303293747200000 := by
          decide +kernel
        have coef2p7p4p3p3p3 : classSum 304888344611713860501504000000 beta2 23 8 3 [7, 4, 3, 3, 3] = 19362471150311810570649600000 := by
          have coef2p7p4p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 7 1 [7, 4, 3, 3, 3, 1] = -474614302862884965580800000 := by
            decide +kernel
          have coef2p7p4p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 6 2 [7, 4, 3, 3, 3, 2] = -6608378692182907345305600000 := by
            decide +kernel
          have coef2p7p4p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 5 3 [7, 4, 3, 3, 3, 3] = 26445464145357602881536000000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 7 1 [7, 4, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 6 2 [7, 4, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 5 3 [7, 4, 3, 3, 3, 3]] : List ℤ).sum = 19362471150311810570649600000
          refine (sumConsEq coef2p7p4p3p3p3p1 (sumConsEq coef2p7p4p3p3p3p2 (sumConsEq coef2p7p4p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 10 1 [7, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 9 2 [7, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 8 3 [7, 4, 3, 3, 3]] : List ℤ).sum = 19350304512292637552148480000
        refine (sumConsEq coef2p7p4p3p3p1 (sumConsEq coef2p7p4p3p3p2 (sumConsEq coef2p7p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 13 1 [7, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 12 2 [7, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 11 3 [7, 4, 3, 3]] : List ℤ).sum = 152927415959680958579343360000
      refine (sumConsEq coef2p7p4p3p1 (sumConsEq coef2p7p4p3p2 (sumConsEq coef2p7p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p7p4p4 : classSum 304888344611713860501504000000 beta2 25 13 4 [7, 4, 4] = -13919604780784793512181760000 := by
      have coef2p7p4p4p1 : classSum 304888344611713860501504000000 beta2 24 12 1 [7, 4, 4, 1] = -16329103222907459432448000000 := by
        decide +kernel
      have coef2p7p4p4p2 : classSum 304888344611713860501504000000 beta2 24 11 2 [7, 4, 4, 2] = -4799336425515409815797760000 := by
        decide +kernel
      have coef2p7p4p4p3 : classSum 304888344611713860501504000000 beta2 24 10 3 [7, 4, 4, 3] = -2318925901477982404608000000 := by
        have coef2p7p4p4p3p1 : classSum 304888344611713860501504000000 beta2 23 9 1 [7, 4, 4, 3, 1] = 1109051518098165497856000000 := by
          decide +kernel
        have coef2p7p4p4p3p2 : classSum 304888344611713860501504000000 beta2 23 8 2 [7, 4, 4, 3, 2] = 1290532675605138033868800000 := by
          decide +kernel
        have coef2p7p4p4p3p3 : classSum 304888344611713860501504000000 beta2 23 7 3 [7, 4, 4, 3, 3] = -4718510095181285936332800000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 9 1 [7, 4, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 8 2 [7, 4, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 7 3 [7, 4, 4, 3, 3]] : List ℤ).sum = -2318925901477982404608000000
        refine (sumConsEq coef2p7p4p4p3p1 (sumConsEq coef2p7p4p4p3p2 (sumConsEq coef2p7p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p7p4p4p4 : classSum 304888344611713860501504000000 beta2 24 9 4 [7, 4, 4, 4] = 9527760769116058140672000000 := by
        have coef2p7p4p4p4p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [7, 4, 4, 4, 1] = -8892576717841654264627200000 := by
          decide +kernel
        have coef2p7p4p4p4p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [7, 4, 4, 4, 2] = 3811104307646423256268800000 := by
          decide +kernel
        have coef2p7p4p4p4p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [7, 4, 4, 4, 3] = 7259246300278901440512000000 := by
          decide +kernel
        have coef2p7p4p4p4p4 : classSum 304888344611713860501504000000 beta2 23 5 4 [7, 4, 4, 4, 4] = 7349986879032387708518400000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [7, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [7, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [7, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 5 4 [7, 4, 4, 4, 4]] : List ℤ).sum = 9527760769116058140672000000
        refine (sumConsEq coef2p7p4p4p4p1 (sumConsEq coef2p7p4p4p4p2 (sumConsEq coef2p7p4p4p4p3 (sumConsEq coef2p7p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 12 1 [7, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 11 2 [7, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 10 3 [7, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 9 4 [7, 4, 4, 4]] : List ℤ).sum = -13919604780784793512181760000
      refine (sumConsEq coef2p7p4p4p1 (sumConsEq coef2p7p4p4p2 (sumConsEq coef2p7p4p4p3 (sumConsEq coef2p7p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 16 1 [7, 4, 1], classSum 304888344611713860501504000000 beta2 25 15 2 [7, 4, 2], classSum 304888344611713860501504000000 beta2 25 14 3 [7, 4, 3], classSum 304888344611713860501504000000 beta2 25 13 4 [7, 4, 4]] : List ℤ).sum = 1664163882908886945890304000
    refine (sumConsEq coef2p7p4p1 (sumConsEq coef2p7p4p2 (sumConsEq coef2p7p4p3 (sumConsEq coef2p7p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p7p5 : classSum 304888344611713860501504000000 beta2 26 16 5 [7, 5] = 80682167079819822170426572800 := by
    have coef2p7p5p1 : classSum 304888344611713860501504000000 beta2 25 15 1 [7, 5, 1] = -10453976504920652106616012800 := by
      decide +kernel
    have coef2p7p5p2 : classSum 304888344611713860501504000000 beta2 25 14 2 [7, 5, 2] = 116749545749534133891366912000 := by
      decide +kernel
    have coef2p7p5p3 : classSum 304888344611713860501504000000 beta2 25 13 3 [7, 5, 3] = -8649511460548570801373184000 := by
      have coef2p7p5p3p1 : classSum 304888344611713860501504000000 beta2 24 12 1 [7, 5, 3, 1] = 4969009935508378849689600000 := by
        decide +kernel
      have coef2p7p5p3p2 : classSum 304888344611713860501504000000 beta2 24 11 2 [7, 5, 3, 2] = -807639525513107365478400000 := by
        decide +kernel
      have coef2p7p5p3p3 : classSum 304888344611713860501504000000 beta2 24 10 3 [7, 5, 3, 3] = -12810881870543842285584384000 := by
        have coef2p7p5p3p3p1 : classSum 304888344611713860501504000000 beta2 23 9 1 [7, 5, 3, 3, 1] = -97678685556942131625984000 := by
          decide +kernel
        have coef2p7p5p3p3p2 : classSum 304888344611713860501504000000 beta2 23 8 2 [7, 5, 3, 3, 2] = -14066470087878399064473600000 := by
          decide +kernel
        have coef2p7p5p3p3p3 : classSum 304888344611713860501504000000 beta2 23 7 3 [7, 5, 3, 3, 3] = 1353266902891498910515200000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 9 1 [7, 5, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 8 2 [7, 5, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 7 3 [7, 5, 3, 3, 3]] : List ℤ).sum = -12810881870543842285584384000
        refine (sumConsEq coef2p7p5p3p3p1 (sumConsEq coef2p7p5p3p3p2 (sumConsEq coef2p7p5p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 12 1 [7, 5, 3, 1], classSum 304888344611713860501504000000 beta2 24 11 2 [7, 5, 3, 2], classSum 304888344611713860501504000000 beta2 24 10 3 [7, 5, 3, 3]] : List ℤ).sum = -8649511460548570801373184000
      refine (sumConsEq coef2p7p5p3p1 (sumConsEq coef2p7p5p3p2 (sumConsEq coef2p7p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p7p5p4 : classSum 304888344611713860501504000000 beta2 25 12 4 [7, 5, 4] = -43974094338322825292808192000 := by
      have coef2p7p5p4p1 : classSum 304888344611713860501504000000 beta2 24 11 1 [7, 5, 4, 1] = -46336424483304558628945920000 := by
        decide +kernel
      have coef2p7p5p4p2 : classSum 304888344611713860501504000000 beta2 24 10 2 [7, 5, 4, 2] = -17274603249707906069839872000 := by
        decide +kernel
      have coef2p7p5p4p3 : classSum 304888344611713860501504000000 beta2 24 9 3 [7, 5, 4, 3] = -2122657390396367661957120000 := by
        have coef2p7p5p4p3p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [7, 5, 4, 3, 1] = 0 := by
          decide +kernel
        have coef2p7p5p4p3p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [7, 5, 4, 3, 2] = -984031165148917750824960000 := by
          decide +kernel
        have coef2p7p5p4p3p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [7, 5, 4, 3, 3] = -1138626225247449911132160000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [7, 5, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [7, 5, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [7, 5, 4, 3, 3]] : List ℤ).sum = -2122657390396367661957120000
        refine (sumConsEq coef2p7p5p4p3p1 (sumConsEq coef2p7p5p4p3p2 (sumConsEq coef2p7p5p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p7p5p4p4 : classSum 304888344611713860501504000000 beta2 24 8 4 [7, 5, 4, 4] = 21759590785086007067934720000 := by
        have coef2p7p5p4p4p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [7, 5, 4, 4, 1] = 17573425418591840570572800000 := by
          decide +kernel
        have coef2p7p5p4p4p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [7, 5, 4, 4, 2] = 254073620509761550417920000 := by
          decide +kernel
        have coef2p7p5p4p4p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [7, 5, 4, 4, 3] = -151234297922477113344000000 := by
          decide +kernel
        have coef2p7p5p4p4p4 : classSum 304888344611713860501504000000 beta2 23 4 4 [7, 5, 4, 4, 4] = 4083326043906882060288000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [7, 5, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [7, 5, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [7, 5, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 4 4 [7, 5, 4, 4, 4]] : List ℤ).sum = 21759590785086007067934720000
        refine (sumConsEq coef2p7p5p4p4p1 (sumConsEq coef2p7p5p4p4p2 (sumConsEq coef2p7p5p4p4p3 (sumConsEq coef2p7p5p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 11 1 [7, 5, 4, 1], classSum 304888344611713860501504000000 beta2 24 10 2 [7, 5, 4, 2], classSum 304888344611713860501504000000 beta2 24 9 3 [7, 5, 4, 3], classSum 304888344611713860501504000000 beta2 24 8 4 [7, 5, 4, 4]] : List ℤ).sum = -43974094338322825292808192000
      refine (sumConsEq coef2p7p5p4p1 (sumConsEq coef2p7p5p4p2 (sumConsEq coef2p7p5p4p3 (sumConsEq coef2p7p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p7p5p5 : classSum 304888344611713860501504000000 beta2 25 11 5 [7, 5, 5] = 27010203634077736479857049600 := by
      have coef2p7p5p5p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [7, 5, 5, 1] = 26297866565527636890678067200 := by
        decide +kernel
      have coef2p7p5p5p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [7, 5, 5, 2] = 575379288351504315334656000 := by
        decide +kernel
      have coef2p7p5p5p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [7, 5, 5, 3] = 3529203576318925916995584000 := by
        have coef2p7p5p5p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [7, 5, 5, 3, 1] = 1076284086881628789964800000 := by
          decide +kernel
        have coef2p7p5p5p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [7, 5, 5, 3, 2] = 1228526613456922417397760000 := by
          decide +kernel
        have coef2p7p5p5p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [7, 5, 5, 3, 3] = 1224392875980374709633024000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [7, 5, 5, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [7, 5, 5, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [7, 5, 5, 3, 3]] : List ℤ).sum = 3529203576318925916995584000
        refine (sumConsEq coef2p7p5p5p3p1 (sumConsEq coef2p7p5p5p3p2 (sumConsEq coef2p7p5p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p7p5p5p4 : classSum 304888344611713860501504000000 beta2 24 7 4 [7, 5, 5, 4] = -5273842437152621896531968000 := by
        have coef2p7p5p5p4p1 : classSum 304888344611713860501504000000 beta2 23 6 1 [7, 5, 5, 4, 1] = -5544249361838010975191040000 := by
          decide +kernel
        have coef2p7p5p5p4p2 : classSum 304888344611713860501504000000 beta2 23 5 2 [7, 5, 5, 4, 2] = 361147503438875346665472000 := by
          decide +kernel
        have coef2p7p5p5p4p3 : classSum 304888344611713860501504000000 beta2 23 4 3 [7, 5, 5, 4, 3] = 399258546515339579228160000 := by
          decide +kernel
        have coef2p7p5p5p4p4 : classSum 304888344611713860501504000000 beta2 23 3 4 [7, 5, 5, 4, 4] = -489999125268825847234560000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 6 1 [7, 5, 5, 4, 1], classSum 304888344611713860501504000000 beta2 23 5 2 [7, 5, 5, 4, 2], classSum 304888344611713860501504000000 beta2 23 4 3 [7, 5, 5, 4, 3], classSum 304888344611713860501504000000 beta2 23 3 4 [7, 5, 5, 4, 4]] : List ℤ).sum = -5273842437152621896531968000
        refine (sumConsEq coef2p7p5p5p4p1 (sumConsEq coef2p7p5p5p4p2 (sumConsEq coef2p7p5p5p4p3 (sumConsEq coef2p7p5p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      have coef2p7p5p5p5 : classSum 304888344611713860501504000000 beta2 24 6 5 [7, 5, 5, 5] = 1881596641032291253380710400 := by
        have coef2p7p5p5p5p1 : classSum 304888344611713860501504000000 beta2 23 5 1 [7, 5, 5, 5, 1] = 1006131537218655739654963200 := by
          decide +kernel
        have coef2p7p5p5p5p2 : classSum 304888344611713860501504000000 beta2 23 4 2 [7, 5, 5, 5, 2] = 587998950322591016681472000 := by
          decide +kernel
        have coef2p7p5p5p5p3 : classSum 304888344611713860501504000000 beta2 23 3 3 [7, 5, 5, 5, 3] = -1045331467240161807433728000 := by
          decide +kernel
        have coef2p7p5p5p5p4 : classSum 304888344611713860501504000000 beta2 23 2 4 [7, 5, 5, 5, 4] = -1175997900645182033362944000 := by
          decide +kernel
        have coef2p7p5p5p5p5 : classSum 304888344611713860501504000000 beta2 23 1 5 [7, 5, 5, 5, 5] = 2508795521376388337840947200 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 5 1 [7, 5, 5, 5, 1], classSum 304888344611713860501504000000 beta2 23 4 2 [7, 5, 5, 5, 2], classSum 304888344611713860501504000000 beta2 23 3 3 [7, 5, 5, 5, 3], classSum 304888344611713860501504000000 beta2 23 2 4 [7, 5, 5, 5, 4], classSum 304888344611713860501504000000 beta2 23 1 5 [7, 5, 5, 5, 5]] : List ℤ).sum = 1881596641032291253380710400
        refine (sumConsEq coef2p7p5p5p5p1 (sumConsEq coef2p7p5p5p5p2 (sumConsEq coef2p7p5p5p5p3 (sumConsEq coef2p7p5p5p5p4 (sumConsEq coef2p7p5p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [7, 5, 5, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [7, 5, 5, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [7, 5, 5, 3], classSum 304888344611713860501504000000 beta2 24 7 4 [7, 5, 5, 4], classSum 304888344611713860501504000000 beta2 24 6 5 [7, 5, 5, 5]] : List ℤ).sum = 27010203634077736479857049600
      refine (sumConsEq coef2p7p5p5p1 (sumConsEq coef2p7p5p5p2 (sumConsEq coef2p7p5p5p3 (sumConsEq coef2p7p5p5p4 (sumConsEq coef2p7p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 15 1 [7, 5, 1], classSum 304888344611713860501504000000 beta2 25 14 2 [7, 5, 2], classSum 304888344611713860501504000000 beta2 25 13 3 [7, 5, 3], classSum 304888344611713860501504000000 beta2 25 12 4 [7, 5, 4], classSum 304888344611713860501504000000 beta2 25 11 5 [7, 5, 5]] : List ℤ).sum = 80682167079819822170426572800
    refine (sumConsEq coef2p7p5p1 (sumConsEq coef2p7p5p2 (sumConsEq coef2p7p5p3 (sumConsEq coef2p7p5p4 (sumConsEq coef2p7p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p7p6 : classSum 304888344611713860501504000000 beta2 26 15 6 [7, 6] = -10566236281517067652300800000 := by
    have coef2p7p6p1 : classSum 304888344611713860501504000000 beta2 25 14 1 [7, 6, 1] = -8246065653307213008076800000 := by
      decide +kernel
    have coef2p7p6p2 : classSum 304888344611713860501504000000 beta2 25 13 2 [7, 6, 2] = 34285450149658816437288960000 := by
      decide +kernel
    have coef2p7p6p3 : classSum 304888344611713860501504000000 beta2 25 12 3 [7, 6, 3] = -57044432027765044692910080000 := by
      have coef2p7p6p3p1 : classSum 304888344611713860501504000000 beta2 24 11 1 [7, 6, 3, 1] = -50543311438067568235315200000 := by
        decide +kernel
      have coef2p7p6p3p2 : classSum 304888344611713860501504000000 beta2 24 10 2 [7, 6, 3, 2] = 319981900962396638085120000 := by
        decide +kernel
      have coef2p7p6p3p3 : classSum 304888344611713860501504000000 beta2 24 9 3 [7, 6, 3, 3] = -6821102490659873095680000000 := by
        have coef2p7p6p3p3p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [7, 6, 3, 3, 1] = -2153377246138974535680000000 := by
          decide +kernel
        have coef2p7p6p3p3p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [7, 6, 3, 3, 2] = 112025405868501565440000000 := by
          decide +kernel
        have coef2p7p6p3p3p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [7, 6, 3, 3, 3] = -4779750650389400125440000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [7, 6, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [7, 6, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [7, 6, 3, 3, 3]] : List ℤ).sum = -6821102490659873095680000000
        refine (sumConsEq coef2p7p6p3p3p1 (sumConsEq coef2p7p6p3p3p2 (sumConsEq coef2p7p6p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 11 1 [7, 6, 3, 1], classSum 304888344611713860501504000000 beta2 24 10 2 [7, 6, 3, 2], classSum 304888344611713860501504000000 beta2 24 9 3 [7, 6, 3, 3]] : List ℤ).sum = -57044432027765044692910080000
      refine (sumConsEq coef2p7p6p3p1 (sumConsEq coef2p7p6p3p2 (sumConsEq coef2p7p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p7p6p4 : classSum 304888344611713860501504000000 beta2 25 11 4 [7, 6, 4] = 17389927803779235006382080000 := by
      have coef2p7p6p4p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [7, 6, 4, 1] = 19164410232736299802951680000 := by
        decide +kernel
      have coef2p7p6p4p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [7, 6, 4, 2] = 2240508117370031308800000000 := by
        decide +kernel
      have coef2p7p6p4p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [7, 6, 4, 3] = -3652028231313151033344000000 := by
        have coef2p7p6p4p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [7, 6, 4, 3, 1] = -3085179677618533112217600000 := by
          decide +kernel
        have coef2p7p6p4p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [7, 6, 4, 3, 2] = -1014950177168624182886400000 := by
          decide +kernel
        have coef2p7p6p4p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [7, 6, 4, 3, 3] = 448101623474006261760000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [7, 6, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [7, 6, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [7, 6, 4, 3, 3]] : List ℤ).sum = -3652028231313151033344000000
        refine (sumConsEq coef2p7p6p4p3p1 (sumConsEq coef2p7p6p4p3p2 (sumConsEq coef2p7p6p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p7p6p4p4 : classSum 304888344611713860501504000000 beta2 24 7 4 [7, 6, 4, 4] = -362962315013945072025600000 := by
        have coef2p7p6p4p4p1 : classSum 304888344611713860501504000000 beta2 23 6 1 [7, 6, 4, 4, 1] = 0 := by
          decide +kernel
        have coef2p7p6p4p4p2 : classSum 304888344611713860501504000000 beta2 23 5 2 [7, 6, 4, 4, 2] = -362962315013945072025600000 := by
          decide +kernel
        have coef2p7p6p4p4p3 : classSum 304888344611713860501504000000 beta2 23 4 3 [7, 6, 4, 4, 3] = 0 := by
          decide +kernel
        have coef2p7p6p4p4p4 : classSum 304888344611713860501504000000 beta2 23 3 4 [7, 6, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 6 1 [7, 6, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 5 2 [7, 6, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 4 3 [7, 6, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 3 4 [7, 6, 4, 4, 4]] : List ℤ).sum = -362962315013945072025600000
        refine (sumConsEq coef2p7p6p4p4p1 (sumConsEq coef2p7p6p4p4p2 (sumConsEq coef2p7p6p4p4p3 (sumConsEq coef2p7p6p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [7, 6, 4, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [7, 6, 4, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [7, 6, 4, 3], classSum 304888344611713860501504000000 beta2 24 7 4 [7, 6, 4, 4]] : List ℤ).sum = 17389927803779235006382080000
      refine (sumConsEq coef2p7p6p4p1 (sumConsEq coef2p7p6p4p2 (sumConsEq coef2p7p6p4p3 (sumConsEq coef2p7p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p7p6p5 : classSum 304888344611713860501504000000 beta2 25 10 5 [7, 6, 5] = 3048883446117138605015040000 := by
      have coef2p7p6p5p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [7, 6, 5, 1] = 2359255047590642968166400000 := by
        decide +kernel
      have coef2p7p6p5p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [7, 6, 5, 2] = 2437896882510331067105280000 := by
        decide +kernel
      have coef2p7p6p5p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [7, 6, 5, 3] = -1839009062737321698263040000 := by
        decide +kernel
      have coef2p7p6p5p4 : classSum 304888344611713860501504000000 beta2 24 6 4 [7, 6, 5, 4] = 235925504759064296816640000 := by
        have coef2p7p6p5p4p1 : classSum 304888344611713860501504000000 beta2 23 5 1 [7, 6, 5, 4, 1] = 266172364343559719485440000 := by
          decide +kernel
        have coef2p7p6p5p4p2 : classSum 304888344611713860501504000000 beta2 23 4 2 [7, 6, 5, 4, 2] = 60493719168990845337600000 := by
          decide +kernel
        have coef2p7p6p5p4p3 : classSum 304888344611713860501504000000 beta2 23 3 3 [7, 6, 5, 4, 3] = 0 := by
          decide +kernel
        have coef2p7p6p5p4p4 : classSum 304888344611713860501504000000 beta2 23 2 4 [7, 6, 5, 4, 4] = -90740578753486268006400000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 5 1 [7, 6, 5, 4, 1], classSum 304888344611713860501504000000 beta2 23 4 2 [7, 6, 5, 4, 2], classSum 304888344611713860501504000000 beta2 23 3 3 [7, 6, 5, 4, 3], classSum 304888344611713860501504000000 beta2 23 2 4 [7, 6, 5, 4, 4]] : List ℤ).sum = 235925504759064296816640000
        refine (sumConsEq coef2p7p6p5p4p1 (sumConsEq coef2p7p6p5p4p2 (sumConsEq coef2p7p6p5p4p3 (sumConsEq coef2p7p6p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      have coef2p7p6p5p5 : classSum 304888344611713860501504000000 beta2 24 5 5 [7, 6, 5, 5] = -145184926005578028810240000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [7, 6, 5, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [7, 6, 5, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [7, 6, 5, 3], classSum 304888344611713860501504000000 beta2 24 6 4 [7, 6, 5, 4], classSum 304888344611713860501504000000 beta2 24 5 5 [7, 6, 5, 5]] : List ℤ).sum = 3048883446117138605015040000
      refine (sumConsEq coef2p7p6p5p1 (sumConsEq coef2p7p6p5p2 (sumConsEq coef2p7p6p5p3 (sumConsEq coef2p7p6p5p4 (sumConsEq coef2p7p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p7p6p6 : classSum 304888344611713860501504000000 beta2 25 9 6 [7, 6, 6] = 0 := by
      have coef2p7p6p6p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [7, 6, 6, 1] = 0 := by
        decide +kernel
      have coef2p7p6p6p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [7, 6, 6, 2] = 0 := by
        decide +kernel
      have coef2p7p6p6p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [7, 6, 6, 3] = 0 := by
        decide +kernel
      have coef2p7p6p6p4 : classSum 304888344611713860501504000000 beta2 24 5 4 [7, 6, 6, 4] = 0 := by
        decide +kernel
      have coef2p7p6p6p5 : classSum 304888344611713860501504000000 beta2 24 4 5 [7, 6, 6, 5] = 0 := by
        decide +kernel
      have coef2p7p6p6p6 : classSum 304888344611713860501504000000 beta2 24 3 6 [7, 6, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [7, 6, 6, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [7, 6, 6, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [7, 6, 6, 3], classSum 304888344611713860501504000000 beta2 24 5 4 [7, 6, 6, 4], classSum 304888344611713860501504000000 beta2 24 4 5 [7, 6, 6, 5], classSum 304888344611713860501504000000 beta2 24 3 6 [7, 6, 6, 6]] : List ℤ).sum = 0
      refine (sumConsEq coef2p7p6p6p1 (sumConsEq coef2p7p6p6p2 (sumConsEq coef2p7p6p6p3 (sumConsEq coef2p7p6p6p4 (sumConsEq coef2p7p6p6p5 (sumConsEq coef2p7p6p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 14 1 [7, 6, 1], classSum 304888344611713860501504000000 beta2 25 13 2 [7, 6, 2], classSum 304888344611713860501504000000 beta2 25 12 3 [7, 6, 3], classSum 304888344611713860501504000000 beta2 25 11 4 [7, 6, 4], classSum 304888344611713860501504000000 beta2 25 10 5 [7, 6, 5], classSum 304888344611713860501504000000 beta2 25 9 6 [7, 6, 6]] : List ℤ).sum = -10566236281517067652300800000
    refine (sumConsEq coef2p7p6p1 (sumConsEq coef2p7p6p2 (sumConsEq coef2p7p6p3 (sumConsEq coef2p7p6p4 (sumConsEq coef2p7p6p5 (sumConsEq coef2p7p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p7p7 : classSum 304888344611713860501504000000 beta2 26 14 7 [7, 7] = 0 := by
    have coef2p7p7p1 : classSum 304888344611713860501504000000 beta2 25 13 1 [7, 7, 1] = 0 := by
      decide +kernel
    have coef2p7p7p2 : classSum 304888344611713860501504000000 beta2 25 12 2 [7, 7, 2] = 0 := by
      decide +kernel
    have coef2p7p7p3 : classSum 304888344611713860501504000000 beta2 25 11 3 [7, 7, 3] = 0 := by
      have coef2p7p7p3p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [7, 7, 3, 1] = 0 := by
        decide +kernel
      have coef2p7p7p3p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [7, 7, 3, 2] = 0 := by
        decide +kernel
      have coef2p7p7p3p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [7, 7, 3, 3] = 0 := by
        have coef2p7p7p3p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [7, 7, 3, 3, 1] = 0 := by
          decide +kernel
        have coef2p7p7p3p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [7, 7, 3, 3, 2] = 0 := by
          decide +kernel
        have coef2p7p7p3p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [7, 7, 3, 3, 3] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [7, 7, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [7, 7, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [7, 7, 3, 3, 3]] : List ℤ).sum = 0
        refine (sumConsEq coef2p7p7p3p3p1 (sumConsEq coef2p7p7p3p3p2 (sumConsEq coef2p7p7p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [7, 7, 3, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [7, 7, 3, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [7, 7, 3, 3]] : List ℤ).sum = 0
      refine (sumConsEq coef2p7p7p3p1 (sumConsEq coef2p7p7p3p2 (sumConsEq coef2p7p7p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p7p7p4 : classSum 304888344611713860501504000000 beta2 25 10 4 [7, 7, 4] = 0 := by
      have coef2p7p7p4p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [7, 7, 4, 1] = 0 := by
        decide +kernel
      have coef2p7p7p4p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [7, 7, 4, 2] = 0 := by
        decide +kernel
      have coef2p7p7p4p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [7, 7, 4, 3] = 0 := by
        decide +kernel
      have coef2p7p7p4p4 : classSum 304888344611713860501504000000 beta2 24 6 4 [7, 7, 4, 4] = 0 := by
        have coef2p7p7p4p4p1 : classSum 304888344611713860501504000000 beta2 23 5 1 [7, 7, 4, 4, 1] = 0 := by
          decide +kernel
        have coef2p7p7p4p4p2 : classSum 304888344611713860501504000000 beta2 23 4 2 [7, 7, 4, 4, 2] = 0 := by
          decide +kernel
        have coef2p7p7p4p4p3 : classSum 304888344611713860501504000000 beta2 23 3 3 [7, 7, 4, 4, 3] = 0 := by
          decide +kernel
        have coef2p7p7p4p4p4 : classSum 304888344611713860501504000000 beta2 23 2 4 [7, 7, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 5 1 [7, 7, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 4 2 [7, 7, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 3 3 [7, 7, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 2 4 [7, 7, 4, 4, 4]] : List ℤ).sum = 0
        refine (sumConsEq coef2p7p7p4p4p1 (sumConsEq coef2p7p7p4p4p2 (sumConsEq coef2p7p7p4p4p3 (sumConsEq coef2p7p7p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [7, 7, 4, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [7, 7, 4, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [7, 7, 4, 3], classSum 304888344611713860501504000000 beta2 24 6 4 [7, 7, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p7p7p4p1 (sumConsEq coef2p7p7p4p2 (sumConsEq coef2p7p7p4p3 (sumConsEq coef2p7p7p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p7p7p5 : classSum 304888344611713860501504000000 beta2 25 9 5 [7, 7, 5] = 0 := by
      have coef2p7p7p5p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [7, 7, 5, 1] = 0 := by
        decide +kernel
      have coef2p7p7p5p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [7, 7, 5, 2] = 0 := by
        decide +kernel
      have coef2p7p7p5p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [7, 7, 5, 3] = 0 := by
        decide +kernel
      have coef2p7p7p5p4 : classSum 304888344611713860501504000000 beta2 24 5 4 [7, 7, 5, 4] = 0 := by
        decide +kernel
      have coef2p7p7p5p5 : classSum 304888344611713860501504000000 beta2 24 4 5 [7, 7, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [7, 7, 5, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [7, 7, 5, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [7, 7, 5, 3], classSum 304888344611713860501504000000 beta2 24 5 4 [7, 7, 5, 4], classSum 304888344611713860501504000000 beta2 24 4 5 [7, 7, 5, 5]] : List ℤ).sum = 0
      refine (sumConsEq coef2p7p7p5p1 (sumConsEq coef2p7p7p5p2 (sumConsEq coef2p7p7p5p3 (sumConsEq coef2p7p7p5p4 (sumConsEq coef2p7p7p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p7p7p6 : classSum 304888344611713860501504000000 beta2 25 8 6 [7, 7, 6] = 0 := by
      have coef2p7p7p6p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [7, 7, 6, 1] = 0 := by
        decide +kernel
      have coef2p7p7p6p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [7, 7, 6, 2] = 0 := by
        decide +kernel
      have coef2p7p7p6p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [7, 7, 6, 3] = 0 := by
        decide +kernel
      have coef2p7p7p6p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [7, 7, 6, 4] = 0 := by
        decide +kernel
      have coef2p7p7p6p5 : classSum 304888344611713860501504000000 beta2 24 3 5 [7, 7, 6, 5] = 0 := by
        decide +kernel
      have coef2p7p7p6p6 : classSum 304888344611713860501504000000 beta2 24 2 6 [7, 7, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [7, 7, 6, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [7, 7, 6, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [7, 7, 6, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [7, 7, 6, 4], classSum 304888344611713860501504000000 beta2 24 3 5 [7, 7, 6, 5], classSum 304888344611713860501504000000 beta2 24 2 6 [7, 7, 6, 6]] : List ℤ).sum = 0
      refine (sumConsEq coef2p7p7p6p1 (sumConsEq coef2p7p7p6p2 (sumConsEq coef2p7p7p6p3 (sumConsEq coef2p7p7p6p4 (sumConsEq coef2p7p7p6p5 (sumConsEq coef2p7p7p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    have coef2p7p7p7 : classSum 304888344611713860501504000000 beta2 25 7 7 [7, 7, 7] = 0 := by
      have coef2p7p7p7p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [7, 7, 7, 1] = 0 := by
        decide +kernel
      have coef2p7p7p7p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [7, 7, 7, 2] = 0 := by
        decide +kernel
      have coef2p7p7p7p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [7, 7, 7, 3] = 0 := by
        decide +kernel
      have coef2p7p7p7p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [7, 7, 7, 4] = 0 := by
        decide +kernel
      have coef2p7p7p7p5 : classSum 304888344611713860501504000000 beta2 24 2 5 [7, 7, 7, 5] = 0 := by
        decide +kernel
      have coef2p7p7p7p6 : classSum 304888344611713860501504000000 beta2 24 1 6 [7, 7, 7, 6] = 0 := by
        decide +kernel
      have coef2p7p7p7p7 : classSum 304888344611713860501504000000 beta2 24 0 7 [7, 7, 7, 7] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [7, 7, 7, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [7, 7, 7, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [7, 7, 7, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [7, 7, 7, 4], classSum 304888344611713860501504000000 beta2 24 2 5 [7, 7, 7, 5], classSum 304888344611713860501504000000 beta2 24 1 6 [7, 7, 7, 6], classSum 304888344611713860501504000000 beta2 24 0 7 [7, 7, 7, 7]] : List ℤ).sum = 0
      refine (sumConsEq coef2p7p7p7p1 (sumConsEq coef2p7p7p7p2 (sumConsEq coef2p7p7p7p3 (sumConsEq coef2p7p7p7p4 (sumConsEq coef2p7p7p7p5 (sumConsEq coef2p7p7p7p6 (sumConsEq coef2p7p7p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 13 1 [7, 7, 1], classSum 304888344611713860501504000000 beta2 25 12 2 [7, 7, 2], classSum 304888344611713860501504000000 beta2 25 11 3 [7, 7, 3], classSum 304888344611713860501504000000 beta2 25 10 4 [7, 7, 4], classSum 304888344611713860501504000000 beta2 25 9 5 [7, 7, 5], classSum 304888344611713860501504000000 beta2 25 8 6 [7, 7, 6], classSum 304888344611713860501504000000 beta2 25 7 7 [7, 7, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef2p7p7p1 (sumConsEq coef2p7p7p2 (sumConsEq coef2p7p7p3 (sumConsEq coef2p7p7p4 (sumConsEq coef2p7p7p5 (sumConsEq coef2p7p7p6 (sumConsEq coef2p7p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 20 1 [7, 1], classSum 304888344611713860501504000000 beta2 26 19 2 [7, 2], classSum 304888344611713860501504000000 beta2 26 18 3 [7, 3], classSum 304888344611713860501504000000 beta2 26 17 4 [7, 4], classSum 304888344611713860501504000000 beta2 26 16 5 [7, 5], classSum 304888344611713860501504000000 beta2 26 15 6 [7, 6], classSum 304888344611713860501504000000 beta2 26 14 7 [7, 7]] : List ℤ).sum = 17296760143686968620823347200000
  refine (sumConsEq coef2p7p1 (sumConsEq coef2p7p2 (sumConsEq coef2p7p3 (sumConsEq coef2p7p4 (sumConsEq coef2p7p5 (sumConsEq coef2p7p6 (sumConsEq coef2p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p8 :
    classSum 304888344611713860501504000000 beta2 27 20 8 [8] = 6675283930853586722055782400000 := by
  have coef2p8p1 : classSum 304888344611713860501504000000 beta2 26 19 1 [8, 1] = 1053994337083243742692746240000 := by
    decide +kernel
  have coef2p8p2 : classSum 304888344611713860501504000000 beta2 26 18 2 [8, 2] = 4842569178968412674802539520000 := by
    have coef2p8p2p1 : classSum 304888344611713860501504000000 beta2 25 17 1 [8, 2, 1] = 7866506981972031968827219968000 := by
      decide +kernel
    have coef2p8p2p2 : classSum 304888344611713860501504000000 beta2 25 16 2 [8, 2, 2] = -3023937803003619294024680448000 := by
      have coef2p8p2p2p1 : classSum 304888344611713860501504000000 beta2 24 15 1 [8, 2, 2, 1] = -2154692299227502614667895808000 := by
        decide +kernel
      have coef2p8p2p2p2 : classSum 304888344611713860501504000000 beta2 24 14 2 [8, 2, 2, 2] = -869245503776116679356784640000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 15 1 [8, 2, 2, 1], classSum 304888344611713860501504000000 beta2 24 14 2 [8, 2, 2, 2]] : List ℤ).sum = -3023937803003619294024680448000
      refine (sumConsEq coef2p8p2p2p1 (sumConsEq coef2p8p2p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 17 1 [8, 2, 1], classSum 304888344611713860501504000000 beta2 25 16 2 [8, 2, 2]] : List ℤ).sum = 4842569178968412674802539520000
    refine (sumConsEq coef2p8p2p1 (sumConsEq coef2p8p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef2p8p3 : classSum 304888344611713860501504000000 beta2 26 17 3 [8, 3] = 828246998479899159430004736000 := by
    have coef2p8p3p1 : classSum 304888344611713860501504000000 beta2 25 16 1 [8, 3, 1] = 916110602416277663767916544000 := by
      decide +kernel
    have coef2p8p3p2 : classSum 304888344611713860501504000000 beta2 25 15 2 [8, 3, 2] = -224470698786030240259043328000 := by
      decide +kernel
    have coef2p8p3p3 : classSum 304888344611713860501504000000 beta2 25 14 3 [8, 3, 3] = 136607094849651735921131520000 := by
      have coef2p8p3p3p1 : classSum 304888344611713860501504000000 beta2 24 13 1 [8, 3, 3, 1] = 44992595720857480975319040000 := by
        decide +kernel
      have coef2p8p3p3p2 : classSum 304888344611713860501504000000 beta2 24 12 2 [8, 3, 3, 2] = -4773682607571522957312000000 := by
        decide +kernel
      have coef2p8p3p3p3 : classSum 304888344611713860501504000000 beta2 24 11 3 [8, 3, 3, 3] = 96388181736365777903124480000 := by
        have coef2p8p3p3p3p1 : classSum 304888344611713860501504000000 beta2 23 10 1 [8, 3, 3, 3, 1] = 14429998046324248350842880000 := by
          decide +kernel
        have coef2p8p3p3p3p2 : classSum 304888344611713860501504000000 beta2 23 9 2 [8, 3, 3, 3, 2] = 2643822917122859548876800000 := by
          decide +kernel
        have coef2p8p3p3p3p3 : classSum 304888344611713860501504000000 beta2 23 8 3 [8, 3, 3, 3, 3] = 79314360772918670003404800000 := by
          have coef2p8p3p3p3p3p1 : classSum 304888344611713860501504000000 beta2 22 7 1 [8, 3, 3, 3, 3, 1] = -1531107234707745145651200000 := by
            decide +kernel
          have coef2p8p3p3p3p3p2 : classSum 304888344611713860501504000000 beta2 22 6 2 [8, 3, 3, 3, 3, 2] = -1493205305722235449344000000 := by
            decide +kernel
          have coef2p8p3p3p3p3p3 : classSum 304888344611713860501504000000 beta2 22 5 3 [8, 3, 3, 3, 3, 3] = 82338673313348650598400000000 := by
            decide +kernel
          change ([classSum 304888344611713860501504000000 beta2 22 7 1 [8, 3, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 22 6 2 [8, 3, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 22 5 3 [8, 3, 3, 3, 3, 3]] : List ℤ).sum = 79314360772918670003404800000
          refine (sumConsEq coef2p8p3p3p3p3p1 (sumConsEq coef2p8p3p3p3p3p2 (sumConsEq coef2p8p3p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
          decide
        change ([classSum 304888344611713860501504000000 beta2 23 10 1 [8, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 9 2 [8, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 8 3 [8, 3, 3, 3, 3]] : List ℤ).sum = 96388181736365777903124480000
        refine (sumConsEq coef2p8p3p3p3p1 (sumConsEq coef2p8p3p3p3p2 (sumConsEq coef2p8p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 13 1 [8, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 12 2 [8, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 11 3 [8, 3, 3, 3]] : List ℤ).sum = 136607094849651735921131520000
      refine (sumConsEq coef2p8p3p3p1 (sumConsEq coef2p8p3p3p2 (sumConsEq coef2p8p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 16 1 [8, 3, 1], classSum 304888344611713860501504000000 beta2 25 15 2 [8, 3, 2], classSum 304888344611713860501504000000 beta2 25 14 3 [8, 3, 3]] : List ℤ).sum = 828246998479899159430004736000
    refine (sumConsEq coef2p8p3p1 (sumConsEq coef2p8p3p2 (sumConsEq coef2p8p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p8p4 : classSum 304888344611713860501504000000 beta2 26 16 4 [8, 4] = 169774110504793582668840960000 := by
    have coef2p8p4p1 : classSum 304888344611713860501504000000 beta2 25 15 1 [8, 4, 1] = 16369728769573147073064960000 := by
      decide +kernel
    have coef2p8p4p2 : classSum 304888344611713860501504000000 beta2 25 14 2 [8, 4, 2] = 180966533797176240165212160000 := by
      decide +kernel
    have coef2p8p4p3 : classSum 304888344611713860501504000000 beta2 25 13 3 [8, 4, 3] = -5171914254533067938856960000 := by
      have coef2p8p4p3p1 : classSum 304888344611713860501504000000 beta2 24 12 1 [8, 4, 3, 1] = 5345217557411639860592640000 := by
        decide +kernel
      have coef2p8p4p3p2 : classSum 304888344611713860501504000000 beta2 24 11 2 [8, 4, 3, 2] = -2050625054422921155379200000 := by
        decide +kernel
      have coef2p8p4p3p3 : classSum 304888344611713860501504000000 beta2 24 10 3 [8, 4, 3, 3] = -8466506757521786644070400000 := by
        have coef2p8p4p3p3p1 : classSum 304888344611713860501504000000 beta2 23 9 1 [8, 4, 3, 3, 1] = -416921218840606659379200000 := by
          decide +kernel
        have coef2p8p4p3p3p2 : classSum 304888344611713860501504000000 beta2 23 8 2 [8, 4, 3, 3, 2] = -541082710344862561075200000 := by
          decide +kernel
        have coef2p8p4p3p3p3 : classSum 304888344611713860501504000000 beta2 23 7 3 [8, 4, 3, 3, 3] = -7508502828336317423616000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 9 1 [8, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 8 2 [8, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 7 3 [8, 4, 3, 3, 3]] : List ℤ).sum = -8466506757521786644070400000
        refine (sumConsEq coef2p8p4p3p3p1 (sumConsEq coef2p8p4p3p3p2 (sumConsEq coef2p8p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 12 1 [8, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 11 2 [8, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 10 3 [8, 4, 3, 3]] : List ℤ).sum = -5171914254533067938856960000
      refine (sumConsEq coef2p8p4p3p1 (sumConsEq coef2p8p4p3p2 (sumConsEq coef2p8p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p8p4p4 : classSum 304888344611713860501504000000 beta2 25 12 4 [8, 4, 4] = -22390237807422736630579200000 := by
      have coef2p8p4p4p1 : classSum 304888344611713860501504000000 beta2 24 11 1 [8, 4, 4, 1] = -5204980420165253984256000000 := by
        decide +kernel
      have coef2p8p4p4p2 : classSum 304888344611713860501504000000 beta2 24 10 2 [8, 4, 4, 2] = -6616500534108373708800000000 := by
        decide +kernel
      have coef2p8p4p4p3 : classSum 304888344611713860501504000000 beta2 24 9 3 [8, 4, 4, 3] = -10568756853149108937523200000 := by
        have coef2p8p4p4p3p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [8, 4, 4, 3, 1] = -8151528658021516409241600000 := by
          decide +kernel
        have coef2p8p4p4p3p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [8, 4, 4, 3, 2] = -4340424350375093152972800000 := by
          decide +kernel
        have coef2p8p4p4p3p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [8, 4, 4, 3, 3] = 1923196155247500624691200000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [8, 4, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [8, 4, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [8, 4, 4, 3, 3]] : List ℤ).sum = -10568756853149108937523200000
        refine (sumConsEq coef2p8p4p4p3p1 (sumConsEq coef2p8p4p4p3p2 (sumConsEq coef2p8p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p8p4p4p4 : classSum 304888344611713860501504000000 beta2 24 8 4 [8, 4, 4, 4] = 0 := by
        have coef2p8p4p4p4p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [8, 4, 4, 4, 1] = 0 := by
          decide +kernel
        have coef2p8p4p4p4p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [8, 4, 4, 4, 2] = 0 := by
          decide +kernel
        have coef2p8p4p4p4p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [8, 4, 4, 4, 3] = 0 := by
          decide +kernel
        have coef2p8p4p4p4p4 : classSum 304888344611713860501504000000 beta2 23 4 4 [8, 4, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [8, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [8, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [8, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 4 4 [8, 4, 4, 4, 4]] : List ℤ).sum = 0
        refine (sumConsEq coef2p8p4p4p4p1 (sumConsEq coef2p8p4p4p4p2 (sumConsEq coef2p8p4p4p4p3 (sumConsEq coef2p8p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 11 1 [8, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 10 2 [8, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 9 3 [8, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 8 4 [8, 4, 4, 4]] : List ℤ).sum = -22390237807422736630579200000
      refine (sumConsEq coef2p8p4p4p1 (sumConsEq coef2p8p4p4p2 (sumConsEq coef2p8p4p4p3 (sumConsEq coef2p8p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 15 1 [8, 4, 1], classSum 304888344611713860501504000000 beta2 25 14 2 [8, 4, 2], classSum 304888344611713860501504000000 beta2 25 13 3 [8, 4, 3], classSum 304888344611713860501504000000 beta2 25 12 4 [8, 4, 4]] : List ℤ).sum = 169774110504793582668840960000
    refine (sumConsEq coef2p8p4p1 (sumConsEq coef2p8p4p2 (sumConsEq coef2p8p4p3 (sumConsEq coef2p8p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p8p5 : classSum 304888344611713860501504000000 beta2 26 15 5 [8, 5] = -362146529713806153662201856000 := by
    have coef2p8p5p1 : classSum 304888344611713860501504000000 beta2 25 14 1 [8, 5, 1] = -388199939055452151926538240000 := by
      decide +kernel
    have coef2p8p5p2 : classSum 304888344611713860501504000000 beta2 25 13 2 [8, 5, 2] = 19380117697768051124060160000 := by
      decide +kernel
    have coef2p8p5p3 : classSum 304888344611713860501504000000 beta2 25 12 3 [8, 5, 3] = -6754499200062950799310848000 := by
      have coef2p8p5p3p1 : classSum 304888344611713860501504000000 beta2 24 11 1 [8, 5, 3, 1] = 1364773609428828392521728000 := by
        decide +kernel
      have coef2p8p5p3p2 : classSum 304888344611713860501504000000 beta2 24 10 2 [8, 5, 3, 2] = -8531227568672215615143936000 := by
        decide +kernel
      have coef2p8p5p3p3 : classSum 304888344611713860501504000000 beta2 24 9 3 [8, 5, 3, 3] = 411954759180436423311360000 := by
        have coef2p8p5p3p3p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [8, 5, 3, 3, 1] = -986234331464331614945280000 := by
          decide +kernel
        have coef2p8p5p3p3p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [8, 5, 3, 3, 2] = 4622728373163717097881600000 := by
          decide +kernel
        have coef2p8p5p3p3p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [8, 5, 3, 3, 3] = -3224539282518949059624960000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [8, 5, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [8, 5, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [8, 5, 3, 3, 3]] : List ℤ).sum = 411954759180436423311360000
        refine (sumConsEq coef2p8p5p3p3p1 (sumConsEq coef2p8p5p3p3p2 (sumConsEq coef2p8p5p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 11 1 [8, 5, 3, 1], classSum 304888344611713860501504000000 beta2 24 10 2 [8, 5, 3, 2], classSum 304888344611713860501504000000 beta2 24 9 3 [8, 5, 3, 3]] : List ℤ).sum = -6754499200062950799310848000
      refine (sumConsEq coef2p8p5p3p1 (sumConsEq coef2p8p5p3p2 (sumConsEq coef2p8p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p8p5p4 : classSum 304888344611713860501504000000 beta2 25 11 4 [8, 5, 4] = 33728273122670845817978880000 := by
      have coef2p8p5p4p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [8, 5, 4, 1] = 33304817088487909900615680000 := by
        decide +kernel
      have coef2p8p5p4p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [8, 5, 4, 2] = 63518405127440387604480000 := by
        decide +kernel
      have coef2p8p5p4p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [8, 5, 4, 3] = -592838447856110284308480000 := by
        have coef2p8p5p4p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [8, 5, 4, 3, 1] = -169382413673174366945280000 := by
          decide +kernel
        have coef2p8p5p4p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [8, 5, 4, 3, 2] = 0 := by
          decide +kernel
        have coef2p8p5p4p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [8, 5, 4, 3, 3] = -423456034182935917363200000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [8, 5, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [8, 5, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [8, 5, 4, 3, 3]] : List ℤ).sum = -592838447856110284308480000
        refine (sumConsEq coef2p8p5p4p3p1 (sumConsEq coef2p8p5p4p3p2 (sumConsEq coef2p8p5p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p8p5p4p4 : classSum 304888344611713860501504000000 beta2 24 7 4 [8, 5, 4, 4] = 952776076911605814067200000 := by
        have coef2p8p5p4p4p1 : classSum 304888344611713860501504000000 beta2 23 6 1 [8, 5, 4, 4, 1] = -264660021364334948352000000 := by
          decide +kernel
        have coef2p8p5p4p4p2 : classSum 304888344611713860501504000000 beta2 23 5 2 [8, 5, 4, 4, 2] = 793980064093004845056000000 := by
          decide +kernel
        have coef2p8p5p4p4p3 : classSum 304888344611713860501504000000 beta2 23 4 3 [8, 5, 4, 4, 3] = 423456034182935917363200000 := by
          decide +kernel
        have coef2p8p5p4p4p4 : classSum 304888344611713860501504000000 beta2 23 3 4 [8, 5, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 6 1 [8, 5, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 5 2 [8, 5, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 4 3 [8, 5, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 3 4 [8, 5, 4, 4, 4]] : List ℤ).sum = 952776076911605814067200000
        refine (sumConsEq coef2p8p5p4p4p1 (sumConsEq coef2p8p5p4p4p2 (sumConsEq coef2p8p5p4p4p3 (sumConsEq coef2p8p5p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [8, 5, 4, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [8, 5, 4, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [8, 5, 4, 3], classSum 304888344611713860501504000000 beta2 24 7 4 [8, 5, 4, 4]] : List ℤ).sum = 33728273122670845817978880000
      refine (sumConsEq coef2p8p5p4p1 (sumConsEq coef2p8p5p4p2 (sumConsEq coef2p8p5p4p3 (sumConsEq coef2p8p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p8p5p5 : classSum 304888344611713860501504000000 beta2 25 10 5 [8, 5, 5] = -20300482278729947878391808000 := by
      have coef2p8p5p5p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [8, 5, 5, 1] = -22104404984349254886359040000 := by
        decide +kernel
      have coef2p8p5p5p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [8, 5, 5, 2] = 1355059309385394935562240000 := by
        decide +kernel
      have coef2p8p5p5p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [8, 5, 5, 3] = 525085482386840537530368000 := by
        decide +kernel
      have coef2p8p5p5p4 : classSum 304888344611713860501504000000 beta2 24 6 4 [8, 5, 5, 4] = 2667773015352496279388160000 := by
        have coef2p8p5p5p4p1 : classSum 304888344611713860501504000000 beta2 23 5 1 [8, 5, 5, 4, 1] = 2561909006806762300047360000 := by
          decide +kernel
        have coef2p8p5p5p4p2 : classSum 304888344611713860501504000000 beta2 23 4 2 [8, 5, 5, 4, 2] = -190555215382321162813440000 := by
          decide +kernel
        have coef2p8p5p5p4p3 : classSum 304888344611713860501504000000 beta2 23 3 3 [8, 5, 5, 4, 3] = 296419223928055142154240000 := by
          decide +kernel
        have coef2p8p5p5p4p4 : classSum 304888344611713860501504000000 beta2 23 2 4 [8, 5, 5, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 5 1 [8, 5, 5, 4, 1], classSum 304888344611713860501504000000 beta2 23 4 2 [8, 5, 5, 4, 2], classSum 304888344611713860501504000000 beta2 23 3 3 [8, 5, 5, 4, 3], classSum 304888344611713860501504000000 beta2 23 2 4 [8, 5, 5, 4, 4]] : List ℤ).sum = 2667773015352496279388160000
        refine (sumConsEq coef2p8p5p5p4p1 (sumConsEq coef2p8p5p5p4p2 (sumConsEq coef2p8p5p5p4p3 (sumConsEq coef2p8p5p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      have coef2p8p5p5p5 : classSum 304888344611713860501504000000 beta2 24 5 5 [8, 5, 5, 5] = -2743995101505424744513536000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [8, 5, 5, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [8, 5, 5, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [8, 5, 5, 3], classSum 304888344611713860501504000000 beta2 24 6 4 [8, 5, 5, 4], classSum 304888344611713860501504000000 beta2 24 5 5 [8, 5, 5, 5]] : List ℤ).sum = -20300482278729947878391808000
      refine (sumConsEq coef2p8p5p5p1 (sumConsEq coef2p8p5p5p2 (sumConsEq coef2p8p5p5p3 (sumConsEq coef2p8p5p5p4 (sumConsEq coef2p8p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 14 1 [8, 5, 1], classSum 304888344611713860501504000000 beta2 25 13 2 [8, 5, 2], classSum 304888344611713860501504000000 beta2 25 12 3 [8, 5, 3], classSum 304888344611713860501504000000 beta2 25 11 4 [8, 5, 4], classSum 304888344611713860501504000000 beta2 25 10 5 [8, 5, 5]] : List ℤ).sum = -362146529713806153662201856000
    refine (sumConsEq coef2p8p5p1 (sumConsEq coef2p8p5p2 (sumConsEq coef2p8p5p3 (sumConsEq coef2p8p5p4 (sumConsEq coef2p8p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p8p6 : classSum 304888344611713860501504000000 beta2 26 14 6 [8, 6] = 180956878607507948686540800000 := by
    have coef2p8p6p1 : classSum 304888344611713860501504000000 beta2 25 13 1 [8, 6, 1] = 162885565607984041950167040000 := by
      decide +kernel
    have coef2p8p6p2 : classSum 304888344611713860501504000000 beta2 25 12 2 [8, 6, 2] = 15353875387569708096307200000 := by
      decide +kernel
    have coef2p8p6p3 : classSum 304888344611713860501504000000 beta2 25 11 3 [8, 6, 3] = 1478828711969111081779200000 := by
      have coef2p8p6p3p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [8, 6, 3, 1] = -1040669343265934333952000000 := by
        decide +kernel
      have coef2p8p6p3p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [8, 6, 3, 2] = -1558226718378411566284800000 := by
        decide +kernel
      have coef2p8p6p3p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [8, 6, 3, 3] = 4077724773613456982016000000 := by
        have coef2p8p6p3p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [8, 6, 3, 3, 1] = 2744622443778288353280000000 := by
          decide +kernel
        have coef2p8p6p3p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [8, 6, 3, 3, 2] = 392088920539755479040000000 := by
          decide +kernel
        have coef2p8p6p3p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [8, 6, 3, 3, 3] = 941013409295413149696000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [8, 6, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [8, 6, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [8, 6, 3, 3, 3]] : List ℤ).sum = 4077724773613456982016000000
        refine (sumConsEq coef2p8p6p3p3p1 (sumConsEq coef2p8p6p3p3p2 (sumConsEq coef2p8p6p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [8, 6, 3, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [8, 6, 3, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [8, 6, 3, 3]] : List ℤ).sum = 1478828711969111081779200000
      refine (sumConsEq coef2p8p6p3p1 (sumConsEq coef2p8p6p3p2 (sumConsEq coef2p8p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p8p6p4 : classSum 304888344611713860501504000000 beta2 25 10 4 [8, 6, 4] = 2381940192279014535168000000 := by
      have coef2p8p6p4p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [8, 6, 4, 1] = 0 := by
        decide +kernel
      have coef2p8p6p4p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [8, 6, 4, 2] = 529320042728669896704000000 := by
        decide +kernel
      have coef2p8p6p4p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [8, 6, 4, 3] = -529320042728669896704000000 := by
        decide +kernel
      have coef2p8p6p4p4 : classSum 304888344611713860501504000000 beta2 24 6 4 [8, 6, 4, 4] = 2381940192279014535168000000 := by
        have coef2p8p6p4p4p1 : classSum 304888344611713860501504000000 beta2 23 5 1 [8, 6, 4, 4, 1] = 0 := by
          decide +kernel
        have coef2p8p6p4p4p2 : classSum 304888344611713860501504000000 beta2 23 4 2 [8, 6, 4, 4, 2] = 2646600213643349483520000000 := by
          decide +kernel
        have coef2p8p6p4p4p3 : classSum 304888344611713860501504000000 beta2 23 3 3 [8, 6, 4, 4, 3] = -264660021364334948352000000 := by
          decide +kernel
        have coef2p8p6p4p4p4 : classSum 304888344611713860501504000000 beta2 23 2 4 [8, 6, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 5 1 [8, 6, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 4 2 [8, 6, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 3 3 [8, 6, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 2 4 [8, 6, 4, 4, 4]] : List ℤ).sum = 2381940192279014535168000000
        refine (sumConsEq coef2p8p6p4p4p1 (sumConsEq coef2p8p6p4p4p2 (sumConsEq coef2p8p6p4p4p3 (sumConsEq coef2p8p6p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [8, 6, 4, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [8, 6, 4, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [8, 6, 4, 3], classSum 304888344611713860501504000000 beta2 24 6 4 [8, 6, 4, 4]] : List ℤ).sum = 2381940192279014535168000000
      refine (sumConsEq coef2p8p6p4p1 (sumConsEq coef2p8p6p4p2 (sumConsEq coef2p8p6p4p3 (sumConsEq coef2p8p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p8p6p5 : classSum 304888344611713860501504000000 beta2 25 9 5 [8, 6, 5] = -1143331292293926976880640000 := by
      have coef2p8p6p5p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [8, 6, 5, 1] = -1333886507676248139694080000 := by
        decide +kernel
      have coef2p8p6p5p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [8, 6, 5, 2] = 317592025637201938022400000 := by
        decide +kernel
      have coef2p8p6p5p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [8, 6, 5, 3] = 0 := by
        decide +kernel
      have coef2p8p6p5p4 : classSum 304888344611713860501504000000 beta2 24 5 4 [8, 6, 5, 4] = 0 := by
        decide +kernel
      have coef2p8p6p5p5 : classSum 304888344611713860501504000000 beta2 24 4 5 [8, 6, 5, 5] = -127036810254880775208960000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [8, 6, 5, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [8, 6, 5, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [8, 6, 5, 3], classSum 304888344611713860501504000000 beta2 24 5 4 [8, 6, 5, 4], classSum 304888344611713860501504000000 beta2 24 4 5 [8, 6, 5, 5]] : List ℤ).sum = -1143331292293926976880640000
      refine (sumConsEq coef2p8p6p5p1 (sumConsEq coef2p8p6p5p2 (sumConsEq coef2p8p6p5p3 (sumConsEq coef2p8p6p5p4 (sumConsEq coef2p8p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p8p6p6 : classSum 304888344611713860501504000000 beta2 25 8 6 [8, 6, 6] = 0 := by
      have coef2p8p6p6p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [8, 6, 6, 1] = 0 := by
        decide +kernel
      have coef2p8p6p6p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [8, 6, 6, 2] = 0 := by
        decide +kernel
      have coef2p8p6p6p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [8, 6, 6, 3] = 0 := by
        decide +kernel
      have coef2p8p6p6p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [8, 6, 6, 4] = 0 := by
        decide +kernel
      have coef2p8p6p6p5 : classSum 304888344611713860501504000000 beta2 24 3 5 [8, 6, 6, 5] = 0 := by
        decide +kernel
      have coef2p8p6p6p6 : classSum 304888344611713860501504000000 beta2 24 2 6 [8, 6, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [8, 6, 6, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [8, 6, 6, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [8, 6, 6, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [8, 6, 6, 4], classSum 304888344611713860501504000000 beta2 24 3 5 [8, 6, 6, 5], classSum 304888344611713860501504000000 beta2 24 2 6 [8, 6, 6, 6]] : List ℤ).sum = 0
      refine (sumConsEq coef2p8p6p6p1 (sumConsEq coef2p8p6p6p2 (sumConsEq coef2p8p6p6p3 (sumConsEq coef2p8p6p6p4 (sumConsEq coef2p8p6p6p5 (sumConsEq coef2p8p6p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 13 1 [8, 6, 1], classSum 304888344611713860501504000000 beta2 25 12 2 [8, 6, 2], classSum 304888344611713860501504000000 beta2 25 11 3 [8, 6, 3], classSum 304888344611713860501504000000 beta2 25 10 4 [8, 6, 4], classSum 304888344611713860501504000000 beta2 25 9 5 [8, 6, 5], classSum 304888344611713860501504000000 beta2 25 8 6 [8, 6, 6]] : List ℤ).sum = 180956878607507948686540800000
    refine (sumConsEq coef2p8p6p1 (sumConsEq coef2p8p6p2 (sumConsEq coef2p8p6p3 (sumConsEq coef2p8p6p4 (sumConsEq coef2p8p6p5 (sumConsEq coef2p8p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p8p7 : classSum 304888344611713860501504000000 beta2 26 13 7 [8, 7] = 0 := by
    have coef2p8p7p1 : classSum 304888344611713860501504000000 beta2 25 12 1 [8, 7, 1] = 0 := by
      decide +kernel
    have coef2p8p7p2 : classSum 304888344611713860501504000000 beta2 25 11 2 [8, 7, 2] = 0 := by
      decide +kernel
    have coef2p8p7p3 : classSum 304888344611713860501504000000 beta2 25 10 3 [8, 7, 3] = 0 := by
      have coef2p8p7p3p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [8, 7, 3, 1] = 0 := by
        decide +kernel
      have coef2p8p7p3p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [8, 7, 3, 2] = 0 := by
        decide +kernel
      have coef2p8p7p3p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [8, 7, 3, 3] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [8, 7, 3, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [8, 7, 3, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [8, 7, 3, 3]] : List ℤ).sum = 0
      refine (sumConsEq coef2p8p7p3p1 (sumConsEq coef2p8p7p3p2 (sumConsEq coef2p8p7p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p8p7p4 : classSum 304888344611713860501504000000 beta2 25 9 4 [8, 7, 4] = 0 := by
      have coef2p8p7p4p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [8, 7, 4, 1] = 0 := by
        decide +kernel
      have coef2p8p7p4p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [8, 7, 4, 2] = 0 := by
        decide +kernel
      have coef2p8p7p4p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [8, 7, 4, 3] = 0 := by
        decide +kernel
      have coef2p8p7p4p4 : classSum 304888344611713860501504000000 beta2 24 5 4 [8, 7, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [8, 7, 4, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [8, 7, 4, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [8, 7, 4, 3], classSum 304888344611713860501504000000 beta2 24 5 4 [8, 7, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p8p7p4p1 (sumConsEq coef2p8p7p4p2 (sumConsEq coef2p8p7p4p3 (sumConsEq coef2p8p7p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p8p7p5 : classSum 304888344611713860501504000000 beta2 25 8 5 [8, 7, 5] = 0 := by
      have coef2p8p7p5p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [8, 7, 5, 1] = 0 := by
        decide +kernel
      have coef2p8p7p5p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [8, 7, 5, 2] = 0 := by
        decide +kernel
      have coef2p8p7p5p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [8, 7, 5, 3] = 0 := by
        decide +kernel
      have coef2p8p7p5p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [8, 7, 5, 4] = 0 := by
        decide +kernel
      have coef2p8p7p5p5 : classSum 304888344611713860501504000000 beta2 24 3 5 [8, 7, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [8, 7, 5, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [8, 7, 5, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [8, 7, 5, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [8, 7, 5, 4], classSum 304888344611713860501504000000 beta2 24 3 5 [8, 7, 5, 5]] : List ℤ).sum = 0
      refine (sumConsEq coef2p8p7p5p1 (sumConsEq coef2p8p7p5p2 (sumConsEq coef2p8p7p5p3 (sumConsEq coef2p8p7p5p4 (sumConsEq coef2p8p7p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p8p7p6 : classSum 304888344611713860501504000000 beta2 25 7 6 [8, 7, 6] = 0 := by
      have coef2p8p7p6p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [8, 7, 6, 1] = 0 := by
        decide +kernel
      have coef2p8p7p6p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [8, 7, 6, 2] = 0 := by
        decide +kernel
      have coef2p8p7p6p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [8, 7, 6, 3] = 0 := by
        decide +kernel
      have coef2p8p7p6p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [8, 7, 6, 4] = 0 := by
        decide +kernel
      have coef2p8p7p6p5 : classSum 304888344611713860501504000000 beta2 24 2 5 [8, 7, 6, 5] = 0 := by
        decide +kernel
      have coef2p8p7p6p6 : classSum 304888344611713860501504000000 beta2 24 1 6 [8, 7, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [8, 7, 6, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [8, 7, 6, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [8, 7, 6, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [8, 7, 6, 4], classSum 304888344611713860501504000000 beta2 24 2 5 [8, 7, 6, 5], classSum 304888344611713860501504000000 beta2 24 1 6 [8, 7, 6, 6]] : List ℤ).sum = 0
      refine (sumConsEq coef2p8p7p6p1 (sumConsEq coef2p8p7p6p2 (sumConsEq coef2p8p7p6p3 (sumConsEq coef2p8p7p6p4 (sumConsEq coef2p8p7p6p5 (sumConsEq coef2p8p7p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    have coef2p8p7p7 : classSum 304888344611713860501504000000 beta2 25 6 7 [8, 7, 7] = 0 := by
      have coef2p8p7p7p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [8, 7, 7, 1] = 0 := by
        decide +kernel
      have coef2p8p7p7p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [8, 7, 7, 2] = 0 := by
        decide +kernel
      have coef2p8p7p7p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [8, 7, 7, 3] = 0 := by
        decide +kernel
      have coef2p8p7p7p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [8, 7, 7, 4] = 0 := by
        decide +kernel
      have coef2p8p7p7p5 : classSum 304888344611713860501504000000 beta2 24 1 5 [8, 7, 7, 5] = 0 := by
        decide +kernel
      have coef2p8p7p7p6 : classSum 304888344611713860501504000000 beta2 24 0 6 [8, 7, 7, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [8, 7, 7, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [8, 7, 7, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [8, 7, 7, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [8, 7, 7, 4], classSum 304888344611713860501504000000 beta2 24 1 5 [8, 7, 7, 5], classSum 304888344611713860501504000000 beta2 24 0 6 [8, 7, 7, 6]] : List ℤ).sum = 0
      refine (sumConsEq coef2p8p7p7p1 (sumConsEq coef2p8p7p7p2 (sumConsEq coef2p8p7p7p3 (sumConsEq coef2p8p7p7p4 (sumConsEq coef2p8p7p7p5 (sumConsEq coef2p8p7p7p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 12 1 [8, 7, 1], classSum 304888344611713860501504000000 beta2 25 11 2 [8, 7, 2], classSum 304888344611713860501504000000 beta2 25 10 3 [8, 7, 3], classSum 304888344611713860501504000000 beta2 25 9 4 [8, 7, 4], classSum 304888344611713860501504000000 beta2 25 8 5 [8, 7, 5], classSum 304888344611713860501504000000 beta2 25 7 6 [8, 7, 6], classSum 304888344611713860501504000000 beta2 25 6 7 [8, 7, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef2p8p7p1 (sumConsEq coef2p8p7p2 (sumConsEq coef2p8p7p3 (sumConsEq coef2p8p7p4 (sumConsEq coef2p8p7p5 (sumConsEq coef2p8p7p6 (sumConsEq coef2p8p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p8p8 : classSum 304888344611713860501504000000 beta2 26 12 8 [8, 8] = -38111043076464232562688000000 := by
    have coef2p8p8p1 : classSum 304888344611713860501504000000 beta2 25 11 1 [8, 8, 1] = -19190057049092319880089600000 := by
      decide +kernel
    have coef2p8p8p2 : classSum 304888344611713860501504000000 beta2 25 10 2 [8, 8, 2] = -19697322090040628531097600000 := by
      decide +kernel
    have coef2p8p8p3 : classSum 304888344611713860501504000000 beta2 25 9 3 [8, 8, 3] = 1093928088305917786521600000 := by
      have coef2p8p8p3p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [8, 8, 3, 1] = -2161390174475402078208000000 := by
        decide +kernel
      have coef2p8p8p3p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [8, 8, 3, 2] = -661650053410837370880000000 := by
        decide +kernel
      have coef2p8p8p3p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [8, 8, 3, 3] = 3916968316192157235609600000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [8, 8, 3, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [8, 8, 3, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [8, 8, 3, 3]] : List ℤ).sum = 1093928088305917786521600000
      refine (sumConsEq coef2p8p8p3p1 (sumConsEq coef2p8p8p3p2 (sumConsEq coef2p8p8p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p8p8p4 : classSum 304888344611713860501504000000 beta2 25 8 4 [8, 8, 4] = 0 := by
      have coef2p8p8p4p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [8, 8, 4, 1] = 0 := by
        decide +kernel
      have coef2p8p8p4p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [8, 8, 4, 2] = 0 := by
        decide +kernel
      have coef2p8p8p4p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [8, 8, 4, 3] = 0 := by
        decide +kernel
      have coef2p8p8p4p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [8, 8, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [8, 8, 4, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [8, 8, 4, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [8, 8, 4, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [8, 8, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p8p8p4p1 (sumConsEq coef2p8p8p4p2 (sumConsEq coef2p8p8p4p3 (sumConsEq coef2p8p8p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p8p8p5 : classSum 304888344611713860501504000000 beta2 25 7 5 [8, 8, 5] = -1905552153823211628134400000 := by
      have coef2p8p8p5p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [8, 8, 5, 1] = -1111572089730206783078400000 := by
        decide +kernel
      have coef2p8p8p5p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [8, 8, 5, 2] = 476388038455802907033600000 := by
        decide +kernel
      have coef2p8p8p5p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [8, 8, 5, 3] = -1270368102548807752089600000 := by
        decide +kernel
      have coef2p8p8p5p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [8, 8, 5, 4] = 0 := by
        decide +kernel
      have coef2p8p8p5p5 : classSum 304888344611713860501504000000 beta2 24 2 5 [8, 8, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [8, 8, 5, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [8, 8, 5, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [8, 8, 5, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [8, 8, 5, 4], classSum 304888344611713860501504000000 beta2 24 2 5 [8, 8, 5, 5]] : List ℤ).sum = -1905552153823211628134400000
      refine (sumConsEq coef2p8p8p5p1 (sumConsEq coef2p8p8p5p2 (sumConsEq coef2p8p8p5p3 (sumConsEq coef2p8p8p5p4 (sumConsEq coef2p8p8p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p8p8p6 : classSum 304888344611713860501504000000 beta2 25 6 6 [8, 8, 6] = 1587960128186009690112000000 := by
      have coef2p8p8p6p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [8, 8, 6, 1] = 0 := by
        decide +kernel
      have coef2p8p8p6p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [8, 8, 6, 2] = 1587960128186009690112000000 := by
        decide +kernel
      have coef2p8p8p6p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [8, 8, 6, 3] = 0 := by
        decide +kernel
      have coef2p8p8p6p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [8, 8, 6, 4] = 0 := by
        decide +kernel
      have coef2p8p8p6p5 : classSum 304888344611713860501504000000 beta2 24 1 5 [8, 8, 6, 5] = 0 := by
        decide +kernel
      have coef2p8p8p6p6 : classSum 304888344611713860501504000000 beta2 24 0 6 [8, 8, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [8, 8, 6, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [8, 8, 6, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [8, 8, 6, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [8, 8, 6, 4], classSum 304888344611713860501504000000 beta2 24 1 5 [8, 8, 6, 5], classSum 304888344611713860501504000000 beta2 24 0 6 [8, 8, 6, 6]] : List ℤ).sum = 1587960128186009690112000000
      refine (sumConsEq coef2p8p8p6p1 (sumConsEq coef2p8p8p6p2 (sumConsEq coef2p8p8p6p3 (sumConsEq coef2p8p8p6p4 (sumConsEq coef2p8p8p6p5 (sumConsEq coef2p8p8p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    have coef2p8p8p7 : classSum 304888344611713860501504000000 beta2 25 5 7 [8, 8, 7] = 0 := by
      decide +kernel
    have coef2p8p8p8 : classSum 304888344611713860501504000000 beta2 25 4 8 [8, 8, 8] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 11 1 [8, 8, 1], classSum 304888344611713860501504000000 beta2 25 10 2 [8, 8, 2], classSum 304888344611713860501504000000 beta2 25 9 3 [8, 8, 3], classSum 304888344611713860501504000000 beta2 25 8 4 [8, 8, 4], classSum 304888344611713860501504000000 beta2 25 7 5 [8, 8, 5], classSum 304888344611713860501504000000 beta2 25 6 6 [8, 8, 6], classSum 304888344611713860501504000000 beta2 25 5 7 [8, 8, 7], classSum 304888344611713860501504000000 beta2 25 4 8 [8, 8, 8]] : List ℤ).sum = -38111043076464232562688000000
    refine (sumConsEq coef2p8p8p1 (sumConsEq coef2p8p8p2 (sumConsEq coef2p8p8p3 (sumConsEq coef2p8p8p4 (sumConsEq coef2p8p8p5 (sumConsEq coef2p8p8p6 (sumConsEq coef2p8p8p7 (sumConsEq coef2p8p8p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 19 1 [8, 1], classSum 304888344611713860501504000000 beta2 26 18 2 [8, 2], classSum 304888344611713860501504000000 beta2 26 17 3 [8, 3], classSum 304888344611713860501504000000 beta2 26 16 4 [8, 4], classSum 304888344611713860501504000000 beta2 26 15 5 [8, 5], classSum 304888344611713860501504000000 beta2 26 14 6 [8, 6], classSum 304888344611713860501504000000 beta2 26 13 7 [8, 7], classSum 304888344611713860501504000000 beta2 26 12 8 [8, 8]] : List ℤ).sum = 6675283930853586722055782400000
  refine (sumConsEq coef2p8p1 (sumConsEq coef2p8p2 (sumConsEq coef2p8p3 (sumConsEq coef2p8p4 (sumConsEq coef2p8p5 (sumConsEq coef2p8p6 (sumConsEq coef2p8p7 (sumConsEq coef2p8p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p9 :
    classSum 304888344611713860501504000000 beta2 27 19 9 [9] = 4261285122653348907083366400000 := by
  have coef2p9p1 : classSum 304888344611713860501504000000 beta2 26 18 1 [9, 1] = 5108053714791836341397889024000 := by
    decide +kernel
  have coef2p9p2 : classSum 304888344611713860501504000000 beta2 26 17 2 [9, 2] = 56140498924084877905354752000 := by
    have coef2p9p2p1 : classSum 304888344611713860501504000000 beta2 25 16 1 [9, 2, 1] = 154264009465106589778329600000 := by
      decide +kernel
    have coef2p9p2p2 : classSum 304888344611713860501504000000 beta2 25 15 2 [9, 2, 2] = -98123510541021711872974848000 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 16 1 [9, 2, 1], classSum 304888344611713860501504000000 beta2 25 15 2 [9, 2, 2]] : List ℤ).sum = 56140498924084877905354752000
    refine (sumConsEq coef2p9p2p1 (sumConsEq coef2p9p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef2p9p3 : classSum 304888344611713860501504000000 beta2 26 16 3 [9, 3] = -916103096087006234242547712000 := by
    have coef2p9p3p1 : classSum 304888344611713860501504000000 beta2 25 15 1 [9, 3, 1] = -1357063491507179922681126912000 := by
      decide +kernel
    have coef2p9p3p2 : classSum 304888344611713860501504000000 beta2 25 14 2 [9, 3, 2] = 434841349924458055292313600000 := by
      decide +kernel
    have coef2p9p3p3 : classSum 304888344611713860501504000000 beta2 25 13 3 [9, 3, 3] = 6119045495715633146265600000 := by
      have coef2p9p3p3p1 : classSum 304888344611713860501504000000 beta2 24 12 1 [9, 3, 3, 1] = 2025360991536951791923200000 := by
        decide +kernel
      have coef2p9p3p3p2 : classSum 304888344611713860501504000000 beta2 24 11 2 [9, 3, 3, 2] = 6843597036567426725990400000 := by
        decide +kernel
      have coef2p9p3p3p3 : classSum 304888344611713860501504000000 beta2 24 10 3 [9, 3, 3, 3] = -2749912532388745371648000000 := by
        have coef2p9p3p3p3p1 : classSum 304888344611713860501504000000 beta2 23 9 1 [9, 3, 3, 3, 1] = 2952810769225994630553600000 := by
          decide +kernel
        have coef2p9p3p3p3p2 : classSum 304888344611713860501504000000 beta2 23 8 2 [9, 3, 3, 3, 2] = -2075423641374784129228800000 := by
          decide +kernel
        have coef2p9p3p3p3p3 : classSum 304888344611713860501504000000 beta2 23 7 3 [9, 3, 3, 3, 3] = -3627299660239955872972800000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 9 1 [9, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 8 2 [9, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 7 3 [9, 3, 3, 3, 3]] : List ℤ).sum = -2749912532388745371648000000
        refine (sumConsEq coef2p9p3p3p3p1 (sumConsEq coef2p9p3p3p3p2 (sumConsEq coef2p9p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 12 1 [9, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 11 2 [9, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 10 3 [9, 3, 3, 3]] : List ℤ).sum = 6119045495715633146265600000
      refine (sumConsEq coef2p9p3p3p1 (sumConsEq coef2p9p3p3p2 (sumConsEq coef2p9p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 15 1 [9, 3, 1], classSum 304888344611713860501504000000 beta2 25 14 2 [9, 3, 2], classSum 304888344611713860501504000000 beta2 25 13 3 [9, 3, 3]] : List ℤ).sum = -916103096087006234242547712000
    refine (sumConsEq coef2p9p3p1 (sumConsEq coef2p9p3p2 (sumConsEq coef2p9p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p9p4 : classSum 304888344611713860501504000000 beta2 26 15 4 [9, 4] = 165916627679117599764480000000 := by
    have coef2p9p4p1 : classSum 304888344611713860501504000000 beta2 25 14 1 [9, 4, 1] = 198973146679131635306496000000 := by
      decide +kernel
    have coef2p9p4p2 : classSum 304888344611713860501504000000 beta2 25 13 2 [9, 4, 2] = -9121699791011036771942400000 := by
      decide +kernel
    have coef2p9p4p3 : classSum 304888344611713860501504000000 beta2 25 12 3 [9, 4, 3] = -1552143116476385995161600000 := by
      have coef2p9p4p3p1 : classSum 304888344611713860501504000000 beta2 24 11 1 [9, 4, 3, 1] = 2974150053135529338470400000 := by
        decide +kernel
      have coef2p9p4p3p2 : classSum 304888344611713860501504000000 beta2 24 10 2 [9, 4, 3, 2] = -7080254596235673383731200000 := by
        decide +kernel
      have coef2p9p4p3p3 : classSum 304888344611713860501504000000 beta2 24 9 3 [9, 4, 3, 3] = 2553961426623758050099200000 := by
        have coef2p9p4p3p3p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [9, 4, 3, 3, 1] = 53577706265025713971200000 := by
          decide +kernel
        have coef2p9p4p3p3p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [9, 4, 3, 3, 2] = -1799524774893919417344000000 := by
          decide +kernel
        have coef2p9p4p3p3p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [9, 4, 3, 3, 3] = 4299908495252651753472000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [9, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [9, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [9, 4, 3, 3, 3]] : List ℤ).sum = 2553961426623758050099200000
        refine (sumConsEq coef2p9p4p3p3p1 (sumConsEq coef2p9p4p3p3p2 (sumConsEq coef2p9p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 11 1 [9, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 10 2 [9, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 9 3 [9, 4, 3, 3]] : List ℤ).sum = -1552143116476385995161600000
      refine (sumConsEq coef2p9p4p3p1 (sumConsEq coef2p9p4p3p2 (sumConsEq coef2p9p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p9p4p4 : classSum 304888344611713860501504000000 beta2 25 11 4 [9, 4, 4] = -22382676092526612774912000000 := by
      have coef2p9p4p4p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [9, 4, 4, 1] = -16081247012423399718912000000 := by
        decide +kernel
      have coef2p9p4p4p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [9, 4, 4, 2] = -393209174598440494694400000 := by
        decide +kernel
      have coef2p9p4p4p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [9, 4, 4, 3] = -4887388394528052046233600000 := by
        have coef2p9p4p4p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [9, 4, 4, 3, 1] = 764573395052523184128000000 := by
          decide +kernel
        have coef2p9p4p4p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [9, 4, 4, 3, 2] = -152914679010504636825600000 := by
          decide +kernel
        have coef2p9p4p4p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [9, 4, 4, 3, 3] = -5499047110570070593536000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [9, 4, 4, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [9, 4, 4, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [9, 4, 4, 3, 3]] : List ℤ).sum = -4887388394528052046233600000
        refine (sumConsEq coef2p9p4p4p3p1 (sumConsEq coef2p9p4p4p3p2 (sumConsEq coef2p9p4p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      have coef2p9p4p4p4 : classSum 304888344611713860501504000000 beta2 24 7 4 [9, 4, 4, 4] = -1020831510976720515072000000 := by
        have coef2p9p4p4p4p1 : classSum 304888344611713860501504000000 beta2 23 6 1 [9, 4, 4, 4, 1] = -1814811575069725360128000000 := by
          decide +kernel
        have coef2p9p4p4p4p2 : classSum 304888344611713860501504000000 beta2 23 5 2 [9, 4, 4, 4, 2] = 0 := by
          decide +kernel
        have coef2p9p4p4p4p3 : classSum 304888344611713860501504000000 beta2 23 4 3 [9, 4, 4, 4, 3] = 793980064093004845056000000 := by
          decide +kernel
        have coef2p9p4p4p4p4 : classSum 304888344611713860501504000000 beta2 23 3 4 [9, 4, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 6 1 [9, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 5 2 [9, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 4 3 [9, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 3 4 [9, 4, 4, 4, 4]] : List ℤ).sum = -1020831510976720515072000000
        refine (sumConsEq coef2p9p4p4p4p1 (sumConsEq coef2p9p4p4p4p2 (sumConsEq coef2p9p4p4p4p3 (sumConsEq coef2p9p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [9, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [9, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [9, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 7 4 [9, 4, 4, 4]] : List ℤ).sum = -22382676092526612774912000000
      refine (sumConsEq coef2p9p4p4p1 (sumConsEq coef2p9p4p4p2 (sumConsEq coef2p9p4p4p3 (sumConsEq coef2p9p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 14 1 [9, 4, 1], classSum 304888344611713860501504000000 beta2 25 13 2 [9, 4, 2], classSum 304888344611713860501504000000 beta2 25 12 3 [9, 4, 3], classSum 304888344611713860501504000000 beta2 25 11 4 [9, 4, 4]] : List ℤ).sum = 165916627679117599764480000000
    refine (sumConsEq coef2p9p4p1 (sumConsEq coef2p9p4p2 (sumConsEq coef2p9p4p3 (sumConsEq coef2p9p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p9p5 : classSum 304888344611713860501504000000 beta2 26 14 5 [9, 5] = 72190784707506915192078336000 := by
    have coef2p9p5p1 : classSum 304888344611713860501504000000 beta2 25 13 1 [9, 5, 1] = 52516762501569361630322688000 := by
      decide +kernel
    have coef2p9p5p2 : classSum 304888344611713860501504000000 beta2 25 12 2 [9, 5, 2] = -11914035411057134782242816000 := by
      decide +kernel
    have coef2p9p5p3 : classSum 304888344611713860501504000000 beta2 25 11 3 [9, 5, 3] = 4016230294152040856027136000 := by
      have coef2p9p5p3p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [9, 5, 3, 1] = 116327181453852025552896000 := by
        decide +kernel
      have coef2p9p5p3p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [9, 5, 3, 2] = 2116458651271643908669440000 := by
        decide +kernel
      have coef2p9p5p3p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [9, 5, 3, 3] = 1783444461426544921804800000 := by
        have coef2p9p5p3p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [9, 5, 3, 3, 1] = 1626608893210642730188800000 := by
          decide +kernel
        have coef2p9p5p3p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [9, 5, 3, 3, 2] = 1662457023088563231129600000 := by
          decide +kernel
        have coef2p9p5p3p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [9, 5, 3, 3, 3] = -1505621454872661039513600000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [9, 5, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [9, 5, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [9, 5, 3, 3, 3]] : List ℤ).sum = 1783444461426544921804800000
        refine (sumConsEq coef2p9p5p3p3p1 (sumConsEq coef2p9p5p3p3p2 (sumConsEq coef2p9p5p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [9, 5, 3, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [9, 5, 3, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [9, 5, 3, 3]] : List ℤ).sum = 4016230294152040856027136000
      refine (sumConsEq coef2p9p5p3p1 (sumConsEq coef2p9p5p3p2 (sumConsEq coef2p9p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p9p5p4 : classSum 304888344611713860501504000000 beta2 25 10 4 [9, 5, 4] = 27978345115658265968640000000 := by
      have coef2p9p5p4p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [9, 5, 4, 1] = 22554915154049433931776000000 := by
        decide +kernel
      have coef2p9p5p4p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [9, 5, 4, 2] = 4035435182898097641062400000 := by
        decide +kernel
      have coef2p9p5p4p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [9, 5, 4, 3] = 329354693253394602393600000 := by
        decide +kernel
      have coef2p9p5p4p4 : classSum 304888344611713860501504000000 beta2 24 6 4 [9, 5, 4, 4] = 1058640085457339793408000000 := by
        have coef2p9p5p4p4p1 : classSum 304888344611713860501504000000 beta2 23 5 1 [9, 5, 4, 4, 1] = 793980064093004845056000000 := by
          decide +kernel
        have coef2p9p5p4p4p2 : classSum 304888344611713860501504000000 beta2 23 4 2 [9, 5, 4, 4, 2] = 52932004272866989670400000 := by
          decide +kernel
        have coef2p9p5p4p4p3 : classSum 304888344611713860501504000000 beta2 23 3 3 [9, 5, 4, 4, 3] = 211728017091467958681600000 := by
          decide +kernel
        have coef2p9p5p4p4p4 : classSum 304888344611713860501504000000 beta2 23 2 4 [9, 5, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 5 1 [9, 5, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 4 2 [9, 5, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 3 3 [9, 5, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 2 4 [9, 5, 4, 4, 4]] : List ℤ).sum = 1058640085457339793408000000
        refine (sumConsEq coef2p9p5p4p4p1 (sumConsEq coef2p9p5p4p4p2 (sumConsEq coef2p9p5p4p4p3 (sumConsEq coef2p9p5p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [9, 5, 4, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [9, 5, 4, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [9, 5, 4, 3], classSum 304888344611713860501504000000 beta2 24 6 4 [9, 5, 4, 4]] : List ℤ).sum = 27978345115658265968640000000
      refine (sumConsEq coef2p9p5p4p1 (sumConsEq coef2p9p5p4p2 (sumConsEq coef2p9p5p4p3 (sumConsEq coef2p9p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p9p5p5 : classSum 304888344611713860501504000000 beta2 25 9 5 [9, 5, 5] = -406517792815618480668672000 := by
      have coef2p9p5p5p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [9, 5, 5, 1] = 374254475925490029821952000 := by
        decide +kernel
      have coef2p9p5p5p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [9, 5, 5, 2] = -329085832279310198636544000 := by
        decide +kernel
      have coef2p9p5p5p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [9, 5, 5, 3] = -1671239814908653753860096000 := by
        decide +kernel
      have coef2p9p5p5p4 : classSum 304888344611713860501504000000 beta2 24 5 4 [9, 5, 5, 4] = 0 := by
        decide +kernel
      have coef2p9p5p5p5 : classSum 304888344611713860501504000000 beta2 24 4 5 [9, 5, 5, 5] = 1219553378446855442006016000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [9, 5, 5, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [9, 5, 5, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [9, 5, 5, 3], classSum 304888344611713860501504000000 beta2 24 5 4 [9, 5, 5, 4], classSum 304888344611713860501504000000 beta2 24 4 5 [9, 5, 5, 5]] : List ℤ).sum = -406517792815618480668672000
      refine (sumConsEq coef2p9p5p5p1 (sumConsEq coef2p9p5p5p2 (sumConsEq coef2p9p5p5p3 (sumConsEq coef2p9p5p5p4 (sumConsEq coef2p9p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 13 1 [9, 5, 1], classSum 304888344611713860501504000000 beta2 25 12 2 [9, 5, 2], classSum 304888344611713860501504000000 beta2 25 11 3 [9, 5, 3], classSum 304888344611713860501504000000 beta2 25 10 4 [9, 5, 4], classSum 304888344611713860501504000000 beta2 25 9 5 [9, 5, 5]] : List ℤ).sum = 72190784707506915192078336000
    refine (sumConsEq coef2p9p5p1 (sumConsEq coef2p9p5p2 (sumConsEq coef2p9p5p3 (sumConsEq coef2p9p5p4 (sumConsEq coef2p9p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p9p6 : classSum 304888344611713860501504000000 beta2 26 13 6 [9, 6] = -211134282440364900384768000000 := by
    have coef2p9p6p1 : classSum 304888344611713860501504000000 beta2 25 12 1 [9, 6, 1] = -236432354891101981387776000000 := by
      decide +kernel
    have coef2p9p6p2 : classSum 304888344611713860501504000000 beta2 25 11 2 [9, 6, 2] = 36162462275428612451328000000 := by
      decide +kernel
    have coef2p9p6p3 : classSum 304888344611713860501504000000 beta2 25 10 3 [9, 6, 3] = -4386520730345428426752000000 := by
      have coef2p9p6p3p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [9, 6, 3, 1] = 2658010208685511680000000 := by
        decide +kernel
      have coef2p9p6p3p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [9, 6, 3, 2] = 91837494185948679168000000 := by
        decide +kernel
      have coef2p9p6p3p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [9, 6, 3, 3] = -4481016234740062617600000000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [9, 6, 3, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [9, 6, 3, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [9, 6, 3, 3]] : List ℤ).sum = -4386520730345428426752000000
      refine (sumConsEq coef2p9p6p3p1 (sumConsEq coef2p9p6p3p2 (sumConsEq coef2p9p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p9p6p4 : classSum 304888344611713860501504000000 beta2 25 9 4 [9, 6, 4] = -6477869094346103021568000000 := by
      have coef2p9p6p4p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [9, 6, 4, 1] = 320205951774133641216000000 := by
        decide +kernel
      have coef2p9p6p4p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [9, 6, 4, 2] = -2478562104840597135360000000 := by
        decide +kernel
      have coef2p9p6p4p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [9, 6, 4, 3] = -2731552813093629837312000000 := by
        decide +kernel
      have coef2p9p6p4p4 : classSum 304888344611713860501504000000 beta2 24 5 4 [9, 6, 4, 4] = -1587960128186009690112000000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [9, 6, 4, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [9, 6, 4, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [9, 6, 4, 3], classSum 304888344611713860501504000000 beta2 24 5 4 [9, 6, 4, 4]] : List ℤ).sum = -6477869094346103021568000000
      refine (sumConsEq coef2p9p6p4p1 (sumConsEq coef2p9p6p4p2 (sumConsEq coef2p9p6p4p3 (sumConsEq coef2p9p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p9p6p5 : classSum 304888344611713860501504000000 beta2 25 8 5 [9, 6, 5] = 0 := by
      have coef2p9p6p5p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [9, 6, 5, 1] = 0 := by
        decide +kernel
      have coef2p9p6p5p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [9, 6, 5, 2] = 0 := by
        decide +kernel
      have coef2p9p6p5p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [9, 6, 5, 3] = 0 := by
        decide +kernel
      have coef2p9p6p5p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [9, 6, 5, 4] = 0 := by
        decide +kernel
      have coef2p9p6p5p5 : classSum 304888344611713860501504000000 beta2 24 3 5 [9, 6, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [9, 6, 5, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [9, 6, 5, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [9, 6, 5, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [9, 6, 5, 4], classSum 304888344611713860501504000000 beta2 24 3 5 [9, 6, 5, 5]] : List ℤ).sum = 0
      refine (sumConsEq coef2p9p6p5p1 (sumConsEq coef2p9p6p5p2 (sumConsEq coef2p9p6p5p3 (sumConsEq coef2p9p6p5p4 (sumConsEq coef2p9p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p9p6p6 : classSum 304888344611713860501504000000 beta2 25 7 6 [9, 6, 6] = 0 := by
      have coef2p9p6p6p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [9, 6, 6, 1] = 0 := by
        decide +kernel
      have coef2p9p6p6p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [9, 6, 6, 2] = 0 := by
        decide +kernel
      have coef2p9p6p6p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [9, 6, 6, 3] = 0 := by
        decide +kernel
      have coef2p9p6p6p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [9, 6, 6, 4] = 0 := by
        decide +kernel
      have coef2p9p6p6p5 : classSum 304888344611713860501504000000 beta2 24 2 5 [9, 6, 6, 5] = 0 := by
        decide +kernel
      have coef2p9p6p6p6 : classSum 304888344611713860501504000000 beta2 24 1 6 [9, 6, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [9, 6, 6, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [9, 6, 6, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [9, 6, 6, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [9, 6, 6, 4], classSum 304888344611713860501504000000 beta2 24 2 5 [9, 6, 6, 5], classSum 304888344611713860501504000000 beta2 24 1 6 [9, 6, 6, 6]] : List ℤ).sum = 0
      refine (sumConsEq coef2p9p6p6p1 (sumConsEq coef2p9p6p6p2 (sumConsEq coef2p9p6p6p3 (sumConsEq coef2p9p6p6p4 (sumConsEq coef2p9p6p6p5 (sumConsEq coef2p9p6p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 12 1 [9, 6, 1], classSum 304888344611713860501504000000 beta2 25 11 2 [9, 6, 2], classSum 304888344611713860501504000000 beta2 25 10 3 [9, 6, 3], classSum 304888344611713860501504000000 beta2 25 9 4 [9, 6, 4], classSum 304888344611713860501504000000 beta2 25 8 5 [9, 6, 5], classSum 304888344611713860501504000000 beta2 25 7 6 [9, 6, 6]] : List ℤ).sum = -211134282440364900384768000000
    refine (sumConsEq coef2p9p6p1 (sumConsEq coef2p9p6p2 (sumConsEq coef2p9p6p3 (sumConsEq coef2p9p6p4 (sumConsEq coef2p9p6p5 (sumConsEq coef2p9p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p9p7 : classSum 304888344611713860501504000000 beta2 26 12 7 [9, 7] = -4839497533519267627008000000 := by
    have coef2p9p7p1 : classSum 304888344611713860501504000000 beta2 25 11 1 [9, 7, 1] = -8448405319023534599454720000 := by
      decide +kernel
    have coef2p9p7p2 : classSum 304888344611713860501504000000 beta2 25 10 2 [9, 7, 2] = -3585737197390465231994880000 := by
      decide +kernel
    have coef2p9p7p3 : classSum 304888344611713860501504000000 beta2 25 9 3 [9, 7, 3] = 3877572715128400851763200000 := by
      have coef2p9p7p3p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [9, 7, 3, 1] = 2300255000499898810368000000 := by
        decide +kernel
      have coef2p9p7p3p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [9, 7, 3, 2] = 466025688412966512230400000 := by
        decide +kernel
      have coef2p9p7p3p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [9, 7, 3, 3] = 1111292026215535529164800000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [9, 7, 3, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [9, 7, 3, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [9, 7, 3, 3]] : List ℤ).sum = 3877572715128400851763200000
      refine (sumConsEq coef2p9p7p3p1 (sumConsEq coef2p9p7p3p2 (sumConsEq coef2p9p7p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p9p7p4 : classSum 304888344611713860501504000000 beta2 25 8 4 [9, 7, 4] = -715842343499725003161600000 := by
      have coef2p9p7p4p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [9, 7, 4, 1] = 558726711769151557632000000 := by
        decide +kernel
      have coef2p9p7p4p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [9, 7, 4, 2] = -904885215902821394841600000 := by
        decide +kernel
      have coef2p9p7p4p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [9, 7, 4, 3] = 537721948168807514112000000 := by
        decide +kernel
      have coef2p9p7p4p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [9, 7, 4, 4] = -907405787534862680064000000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [9, 7, 4, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [9, 7, 4, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [9, 7, 4, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [9, 7, 4, 4]] : List ℤ).sum = -715842343499725003161600000
      refine (sumConsEq coef2p9p7p4p1 (sumConsEq coef2p9p7p4p2 (sumConsEq coef2p9p7p4p3 (sumConsEq coef2p9p7p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p9p7p5 : classSum 304888344611713860501504000000 beta2 25 7 5 [9, 7, 5] = 0 := by
      have coef2p9p7p5p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [9, 7, 5, 1] = 696349922878605730775040000 := by
        decide +kernel
      have coef2p9p7p5p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [9, 7, 5, 2] = -669463825470165355069440000 := by
        decide +kernel
      have coef2p9p7p5p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [9, 7, 5, 3] = 215088779267523005644800000 := by
        decide +kernel
      have coef2p9p7p5p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [9, 7, 5, 4] = -241974876675963381350400000 := by
        decide +kernel
      have coef2p9p7p5p5 : classSum 304888344611713860501504000000 beta2 24 2 5 [9, 7, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [9, 7, 5, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [9, 7, 5, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [9, 7, 5, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [9, 7, 5, 4], classSum 304888344611713860501504000000 beta2 24 2 5 [9, 7, 5, 5]] : List ℤ).sum = 0
      refine (sumConsEq coef2p9p7p5p1 (sumConsEq coef2p9p7p5p2 (sumConsEq coef2p9p7p5p3 (sumConsEq coef2p9p7p5p4 (sumConsEq coef2p9p7p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p9p7p6 : classSum 304888344611713860501504000000 beta2 25 6 6 [9, 7, 6] = 4032914611266056355840000000 := by
      have coef2p9p7p6p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [9, 7, 6, 1] = 448101623474006261760000000 := by
        decide +kernel
      have coef2p9p7p6p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [9, 7, 6, 2] = 3091901201970643206144000000 := by
        decide +kernel
      have coef2p9p7p6p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [9, 7, 6, 3] = 896203246948012523520000000 := by
        decide +kernel
      have coef2p9p7p6p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [9, 7, 6, 4] = -403291461126605635584000000 := by
        decide +kernel
      have coef2p9p7p6p5 : classSum 304888344611713860501504000000 beta2 24 1 5 [9, 7, 6, 5] = 0 := by
        decide +kernel
      have coef2p9p7p6p6 : classSum 304888344611713860501504000000 beta2 24 0 6 [9, 7, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [9, 7, 6, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [9, 7, 6, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [9, 7, 6, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [9, 7, 6, 4], classSum 304888344611713860501504000000 beta2 24 1 5 [9, 7, 6, 5], classSum 304888344611713860501504000000 beta2 24 0 6 [9, 7, 6, 6]] : List ℤ).sum = 4032914611266056355840000000
      refine (sumConsEq coef2p9p7p6p1 (sumConsEq coef2p9p7p6p2 (sumConsEq coef2p9p7p6p3 (sumConsEq coef2p9p7p6p4 (sumConsEq coef2p9p7p6p5 (sumConsEq coef2p9p7p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    have coef2p9p7p7 : classSum 304888344611713860501504000000 beta2 25 5 7 [9, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 11 1 [9, 7, 1], classSum 304888344611713860501504000000 beta2 25 10 2 [9, 7, 2], classSum 304888344611713860501504000000 beta2 25 9 3 [9, 7, 3], classSum 304888344611713860501504000000 beta2 25 8 4 [9, 7, 4], classSum 304888344611713860501504000000 beta2 25 7 5 [9, 7, 5], classSum 304888344611713860501504000000 beta2 25 6 6 [9, 7, 6], classSum 304888344611713860501504000000 beta2 25 5 7 [9, 7, 7]] : List ℤ).sum = -4839497533519267627008000000
    refine (sumConsEq coef2p9p7p1 (sumConsEq coef2p9p7p2 (sumConsEq coef2p9p7p3 (sumConsEq coef2p9p7p4 (sumConsEq coef2p9p7p5 (sumConsEq coef2p9p7p6 (sumConsEq coef2p9p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p9p8 : classSum 304888344611713860501504000000 beta2 26 11 8 [9, 8] = 21172801709146795868160000000 := by
    have coef2p9p8p1 : classSum 304888344611713860501504000000 beta2 25 10 1 [9, 8, 1] = 22772524504948998222643200000 := by
      decide +kernel
    have coef2p9p8p2 : classSum 304888344611713860501504000000 beta2 25 9 2 [9, 8, 2] = -799861397901101177241600000 := by
      decide +kernel
    have coef2p9p8p3 : classSum 304888344611713860501504000000 beta2 25 8 3 [9, 8, 3] = -3411173608695872667648000000 := by
      have coef2p9p8p3p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [9, 8, 3, 1] = -3211208259220597373337600000 := by
        decide +kernel
      have coef2p9p8p3p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [9, 8, 3, 2] = -1117453423538303115264000000 := by
        decide +kernel
      have coef2p9p8p3p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [9, 8, 3, 3] = 917488074063027820953600000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [9, 8, 3, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [9, 8, 3, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [9, 8, 3, 3]] : List ℤ).sum = -3411173608695872667648000000
      refine (sumConsEq coef2p9p8p3p1 (sumConsEq coef2p9p8p3p2 (sumConsEq coef2p9p8p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p9p8p4 : classSum 304888344611713860501504000000 beta2 25 7 4 [9, 8, 4] = 1058640085457339793408000000 := by
      have coef2p9p8p4p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [9, 8, 4, 1] = -117626676161926643712000000 := by
        decide +kernel
      have coef2p9p8p4p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [9, 8, 4, 2] = 352880028485779931136000000 := by
        decide +kernel
      have coef2p9p8p4p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [9, 8, 4, 3] = 823386733133486505984000000 := by
        decide +kernel
      have coef2p9p8p4p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [9, 8, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [9, 8, 4, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [9, 8, 4, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [9, 8, 4, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [9, 8, 4, 4]] : List ℤ).sum = 1058640085457339793408000000
      refine (sumConsEq coef2p9p8p4p1 (sumConsEq coef2p9p8p4p2 (sumConsEq coef2p9p8p4p3 (sumConsEq coef2p9p8p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p9p8p5 : classSum 304888344611713860501504000000 beta2 25 6 5 [9, 8, 5] = 846912068365871834726400000 := by
      have coef2p9p8p5p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [9, 8, 5, 1] = 164677346626697301196800000 := by
        decide +kernel
      have coef2p9p8p5p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [9, 8, 5, 2] = 211728017091467958681600000 := by
        decide +kernel
      have coef2p9p8p5p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [9, 8, 5, 3] = 470506704647706574848000000 := by
        decide +kernel
      have coef2p9p8p5p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [9, 8, 5, 4] = 0 := by
        decide +kernel
      have coef2p9p8p5p5 : classSum 304888344611713860501504000000 beta2 24 1 5 [9, 8, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [9, 8, 5, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [9, 8, 5, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [9, 8, 5, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [9, 8, 5, 4], classSum 304888344611713860501504000000 beta2 24 1 5 [9, 8, 5, 5]] : List ℤ).sum = 846912068365871834726400000
      refine (sumConsEq coef2p9p8p5p1 (sumConsEq coef2p9p8p5p2 (sumConsEq coef2p9p8p5p3 (sumConsEq coef2p9p8p5p4 (sumConsEq coef2p9p8p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p9p8p6 : classSum 304888344611713860501504000000 beta2 25 5 6 [9, 8, 6] = 705760056971559862272000000 := by
      decide +kernel
    have coef2p9p8p7 : classSum 304888344611713860501504000000 beta2 25 4 7 [9, 8, 7] = 0 := by
      decide +kernel
    have coef2p9p8p8 : classSum 304888344611713860501504000000 beta2 25 3 8 [9, 8, 8] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 10 1 [9, 8, 1], classSum 304888344611713860501504000000 beta2 25 9 2 [9, 8, 2], classSum 304888344611713860501504000000 beta2 25 8 3 [9, 8, 3], classSum 304888344611713860501504000000 beta2 25 7 4 [9, 8, 4], classSum 304888344611713860501504000000 beta2 25 6 5 [9, 8, 5], classSum 304888344611713860501504000000 beta2 25 5 6 [9, 8, 6], classSum 304888344611713860501504000000 beta2 25 4 7 [9, 8, 7], classSum 304888344611713860501504000000 beta2 25 3 8 [9, 8, 8]] : List ℤ).sum = 21172801709146795868160000000
    refine (sumConsEq coef2p9p8p1 (sumConsEq coef2p9p8p2 (sumConsEq coef2p9p8p3 (sumConsEq coef2p9p8p4 (sumConsEq coef2p9p8p5 (sumConsEq coef2p9p8p6 (sumConsEq coef2p9p8p7 (sumConsEq coef2p9p8p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
    decide
  have coef2p9p9 : classSum 304888344611713860501504000000 beta2 26 10 9 [9, 9] = -30112429097453220790272000000 := by
    have coef2p9p9p1 : classSum 304888344611713860501504000000 beta2 25 9 1 [9, 9, 1] = -29406669040481660928000000000 := by
      decide +kernel
    have coef2p9p9p2 : classSum 304888344611713860501504000000 beta2 25 8 2 [9, 9, 2] = 967152670664730181632000000 := by
      decide +kernel
    have coef2p9p9p3 : classSum 304888344611713860501504000000 beta2 25 7 3 [9, 9, 3] = -418228181909072510976000000 := by
      decide +kernel
    have coef2p9p9p4 : classSum 304888344611713860501504000000 beta2 25 6 4 [9, 9, 4] = 0 := by
      have coef2p9p9p4p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [9, 9, 4, 1] = -313671136431804383232000000 := by
        decide +kernel
      have coef2p9p9p4p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [9, 9, 4, 2] = 313671136431804383232000000 := by
        decide +kernel
      have coef2p9p9p4p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [9, 9, 4, 3] = 0 := by
        decide +kernel
      have coef2p9p9p4p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [9, 9, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [9, 9, 4, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [9, 9, 4, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [9, 9, 4, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [9, 9, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p9p9p4p1 (sumConsEq coef2p9p9p4p2 (sumConsEq coef2p9p9p4p3 (sumConsEq coef2p9p9p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p9p9p5 : classSum 304888344611713860501504000000 beta2 25 5 5 [9, 9, 5] = 0 := by
      decide +kernel
    have coef2p9p9p6 : classSum 304888344611713860501504000000 beta2 25 4 6 [9, 9, 6] = -1254684545727217532928000000 := by
      decide +kernel
    have coef2p9p9p7 : classSum 304888344611713860501504000000 beta2 25 3 7 [9, 9, 7] = 0 := by
      decide +kernel
    have coef2p9p9p8 : classSum 304888344611713860501504000000 beta2 25 2 8 [9, 9, 8] = 0 := by
      decide +kernel
    have coef2p9p9p9 : classSum 304888344611713860501504000000 beta2 25 1 9 [9, 9, 9] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 9 1 [9, 9, 1], classSum 304888344611713860501504000000 beta2 25 8 2 [9, 9, 2], classSum 304888344611713860501504000000 beta2 25 7 3 [9, 9, 3], classSum 304888344611713860501504000000 beta2 25 6 4 [9, 9, 4], classSum 304888344611713860501504000000 beta2 25 5 5 [9, 9, 5], classSum 304888344611713860501504000000 beta2 25 4 6 [9, 9, 6], classSum 304888344611713860501504000000 beta2 25 3 7 [9, 9, 7], classSum 304888344611713860501504000000 beta2 25 2 8 [9, 9, 8], classSum 304888344611713860501504000000 beta2 25 1 9 [9, 9, 9]] : List ℤ).sum = -30112429097453220790272000000
    refine (sumConsEq coef2p9p9p1 (sumConsEq coef2p9p9p2 (sumConsEq coef2p9p9p3 (sumConsEq coef2p9p9p4 (sumConsEq coef2p9p9p5 (sumConsEq coef2p9p9p6 (sumConsEq coef2p9p9p7 (sumConsEq coef2p9p9p8 (sumConsEq coef2p9p9p9 (show ([] : List ℤ).sum = [].sum from rfl)))))))))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 18 1 [9, 1], classSum 304888344611713860501504000000 beta2 26 17 2 [9, 2], classSum 304888344611713860501504000000 beta2 26 16 3 [9, 3], classSum 304888344611713860501504000000 beta2 26 15 4 [9, 4], classSum 304888344611713860501504000000 beta2 26 14 5 [9, 5], classSum 304888344611713860501504000000 beta2 26 13 6 [9, 6], classSum 304888344611713860501504000000 beta2 26 12 7 [9, 7], classSum 304888344611713860501504000000 beta2 26 11 8 [9, 8], classSum 304888344611713860501504000000 beta2 26 10 9 [9, 9]] : List ℤ).sum = 4261285122653348907083366400000
  refine (sumConsEq coef2p9p1 (sumConsEq coef2p9p2 (sumConsEq coef2p9p3 (sumConsEq coef2p9p4 (sumConsEq coef2p9p5 (sumConsEq coef2p9p6 (sumConsEq coef2p9p7 (sumConsEq coef2p9p8 (sumConsEq coef2p9p9 (show ([] : List ℤ).sum = [].sum from rfl)))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p10 :
    classSum 304888344611713860501504000000 beta2 27 18 10 [10] = -3719637804262909098118348800000 := by
  have coef2p10p1 : classSum 304888344611713860501504000000 beta2 26 17 1 [10, 1] = -4551548200449536549149286400000 := by
    decide +kernel
  have coef2p10p2 : classSum 304888344611713860501504000000 beta2 26 16 2 [10, 2] = 868645375190105944614543360000 := by
    have coef2p10p2p1 : classSum 304888344611713860501504000000 beta2 25 15 1 [10, 2, 1] = 772431662202744563782963200000 := by
      decide +kernel
    have coef2p10p2p2 : classSum 304888344611713860501504000000 beta2 25 14 2 [10, 2, 2] = 96213712987361380831580160000 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 15 1 [10, 2, 1], classSum 304888344611713860501504000000 beta2 25 14 2 [10, 2, 2]] : List ℤ).sum = 868645375190105944614543360000
    refine (sumConsEq coef2p10p2p1 (sumConsEq coef2p10p2p2 (show ([] : List ℤ).sum = [].sum from rfl))).trans ?_
    decide
  have coef2p10p3 : classSum 304888344611713860501504000000 beta2 26 15 3 [10, 3] = 95201822504090540097699840000 := by
    have coef2p10p3p1 : classSum 304888344611713860501504000000 beta2 25 14 1 [10, 3, 1] = 90200546281321422647500800000 := by
      decide +kernel
    have coef2p10p3p2 : classSum 304888344611713860501504000000 beta2 25 13 2 [10, 3, 2] = 3924319983452277650841600000 := by
      decide +kernel
    have coef2p10p3p3 : classSum 304888344611713860501504000000 beta2 25 12 3 [10, 3, 3] = 1076956239316839799357440000 := by
      have coef2p10p3p3p1 : classSum 304888344611713860501504000000 beta2 24 11 1 [10, 3, 3, 1] = -5180749324875897095651328000 := by
        decide +kernel
      have coef2p10p3p3p2 : classSum 304888344611713860501504000000 beta2 24 10 2 [10, 3, 3, 2] = -10149087277684528373071872000 := by
        decide +kernel
      have coef2p10p3p3p3 : classSum 304888344611713860501504000000 beta2 24 9 3 [10, 3, 3, 3] = 16406792841877265268080640000 := by
        have coef2p10p3p3p3p1 : classSum 304888344611713860501504000000 beta2 23 8 1 [10, 3, 3, 3, 1] = -168430197723292103639040000 := by
          decide +kernel
        have coef2p10p3p3p3p2 : classSum 304888344611713860501504000000 beta2 23 7 2 [10, 3, 3, 3, 2] = -645322350505503267717120000 := by
          decide +kernel
        have coef2p10p3p3p3p3 : classSum 304888344611713860501504000000 beta2 23 6 3 [10, 3, 3, 3, 3] = 17220545390106060639436800000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 8 1 [10, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 7 2 [10, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 6 3 [10, 3, 3, 3, 3]] : List ℤ).sum = 16406792841877265268080640000
        refine (sumConsEq coef2p10p3p3p3p1 (sumConsEq coef2p10p3p3p3p2 (sumConsEq coef2p10p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 11 1 [10, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 10 2 [10, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 9 3 [10, 3, 3, 3]] : List ℤ).sum = 1076956239316839799357440000
      refine (sumConsEq coef2p10p3p3p1 (sumConsEq coef2p10p3p3p2 (sumConsEq coef2p10p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 14 1 [10, 3, 1], classSum 304888344611713860501504000000 beta2 25 13 2 [10, 3, 2], classSum 304888344611713860501504000000 beta2 25 12 3 [10, 3, 3]] : List ℤ).sum = 95201822504090540097699840000
    refine (sumConsEq coef2p10p3p1 (sumConsEq coef2p10p3p2 (sumConsEq coef2p10p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p10p4 : classSum 304888344611713860501504000000 beta2 26 14 4 [10, 4] = -164430397822000776345944064000 := by
    have coef2p10p4p1 : classSum 304888344611713860501504000000 beta2 25 13 1 [10, 4, 1] = -166999868543703662501658624000 := by
      decide +kernel
    have coef2p10p4p2 : classSum 304888344611713860501504000000 beta2 25 12 2 [10, 4, 2] = 3168661010071740478783488000 := by
      decide +kernel
    have coef2p10p4p3 : classSum 304888344611713860501504000000 beta2 25 11 3 [10, 4, 3] = -10104265912796540896739328000 := by
      have coef2p10p4p3p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [10, 4, 3, 1] = -219592200583436768575488000 := by
        decide +kernel
      have coef2p10p4p3p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [10, 4, 3, 2] = -3900836657747093010186240000 := by
        decide +kernel
      have coef2p10p4p3p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [10, 4, 3, 3] = -5983837054466011117977600000 := by
        have coef2p10p4p3p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [10, 4, 3, 3, 1] = 1306664334050202259292160000 := by
          decide +kernel
        have coef2p10p4p3p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [10, 4, 3, 3, 2] = -797508864377862644367360000 := by
          decide +kernel
        have coef2p10p4p3p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [10, 4, 3, 3, 3] = -6492992524138350732902400000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [10, 4, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [10, 4, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [10, 4, 3, 3, 3]] : List ℤ).sum = -5983837054466011117977600000
        refine (sumConsEq coef2p10p4p3p3p1 (sumConsEq coef2p10p4p3p3p2 (sumConsEq coef2p10p4p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [10, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [10, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [10, 4, 3, 3]] : List ℤ).sum = -10104265912796540896739328000
      refine (sumConsEq coef2p10p4p3p1 (sumConsEq coef2p10p4p3p2 (sumConsEq coef2p10p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p10p4p4 : classSum 304888344611713860501504000000 beta2 25 10 4 [10, 4, 4] = 9505075624427686573670400000 := by
      have coef2p10p4p4p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [10, 4, 4, 1] = -1101489803202041642188800000 := by
        decide +kernel
      have coef2p10p4p4p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [10, 4, 4, 2] = 12104793205715068152053760000 := by
        decide +kernel
      have coef2p10p4p4p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [10, 4, 4, 3] = -69063662717931215093760000 := by
        decide +kernel
      have coef2p10p4p4p4 : classSum 304888344611713860501504000000 beta2 24 6 4 [10, 4, 4, 4] = -1429164115367408721100800000 := by
        have coef2p10p4p4p4p1 : classSum 304888344611713860501504000000 beta2 23 5 1 [10, 4, 4, 4, 1] = 0 := by
          decide +kernel
        have coef2p10p4p4p4p2 : classSum 304888344611713860501504000000 beta2 23 4 2 [10, 4, 4, 4, 2] = -1429164115367408721100800000 := by
          decide +kernel
        have coef2p10p4p4p4p3 : classSum 304888344611713860501504000000 beta2 23 3 3 [10, 4, 4, 4, 3] = 0 := by
          decide +kernel
        have coef2p10p4p4p4p4 : classSum 304888344611713860501504000000 beta2 23 2 4 [10, 4, 4, 4, 4] = 0 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 5 1 [10, 4, 4, 4, 1], classSum 304888344611713860501504000000 beta2 23 4 2 [10, 4, 4, 4, 2], classSum 304888344611713860501504000000 beta2 23 3 3 [10, 4, 4, 4, 3], classSum 304888344611713860501504000000 beta2 23 2 4 [10, 4, 4, 4, 4]] : List ℤ).sum = -1429164115367408721100800000
        refine (sumConsEq coef2p10p4p4p4p1 (sumConsEq coef2p10p4p4p4p2 (sumConsEq coef2p10p4p4p4p3 (sumConsEq coef2p10p4p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [10, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [10, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [10, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 6 4 [10, 4, 4, 4]] : List ℤ).sum = 9505075624427686573670400000
      refine (sumConsEq coef2p10p4p4p1 (sumConsEq coef2p10p4p4p2 (sumConsEq coef2p10p4p4p3 (sumConsEq coef2p10p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 13 1 [10, 4, 1], classSum 304888344611713860501504000000 beta2 25 12 2 [10, 4, 2], classSum 304888344611713860501504000000 beta2 25 11 3 [10, 4, 3], classSum 304888344611713860501504000000 beta2 25 10 4 [10, 4, 4]] : List ℤ).sum = -164430397822000776345944064000
    refine (sumConsEq coef2p10p4p1 (sumConsEq coef2p10p4p2 (sumConsEq coef2p10p4p3 (sumConsEq coef2p10p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p10p5 : classSum 304888344611713860501504000000 beta2 26 13 5 [10, 5] = -36015540644450389680193536000 := by
    have coef2p10p5p1 : classSum 304888344611713860501504000000 beta2 25 12 1 [10, 5, 1] = -35077990220513886585139200000 := by
      decide +kernel
    have coef2p10p5p2 : classSum 304888344611713860501504000000 beta2 25 11 2 [10, 5, 2] = -2924724288475504963768320000 := by
      decide +kernel
    have coef2p10p5p3 : classSum 304888344611713860501504000000 beta2 25 10 3 [10, 5, 3] = -168822286643831859118080000 := by
      have coef2p10p5p3p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [10, 5, 3, 1] = -5531254414757264793600000 := by
        decide +kernel
      have coef2p10p5p3p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [10, 5, 3, 2] = -3009184442912488362762240000 := by
        decide +kernel
      have coef2p10p5p3p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [10, 5, 3, 3] = 2845893410683413768437760000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [10, 5, 3, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [10, 5, 3, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [10, 5, 3, 3]] : List ℤ).sum = -168822286643831859118080000
      refine (sumConsEq coef2p10p5p3p1 (sumConsEq coef2p10p5p3p2 (sumConsEq coef2p10p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p10p5p4 : classSum 304888344611713860501504000000 beta2 25 9 4 [10, 5, 4] = -3419105007431362578481152000 := by
      have coef2p10p5p4p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [10, 5, 4, 1] = -1152859053063043035021312000 := by
        decide +kernel
      have coef2p10p5p4p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [10, 5, 4, 2] = -818026317462678706077696000 := by
        decide +kernel
      have coef2p10p5p4p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [10, 5, 4, 3] = -1448219636905640837382144000 := by
        decide +kernel
      have coef2p10p5p4p4 : classSum 304888344611713860501504000000 beta2 24 5 4 [10, 5, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [10, 5, 4, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [10, 5, 4, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [10, 5, 4, 3], classSum 304888344611713860501504000000 beta2 24 5 4 [10, 5, 4, 4]] : List ℤ).sum = -3419105007431362578481152000
      refine (sumConsEq coef2p10p5p4p1 (sumConsEq coef2p10p5p4p2 (sumConsEq coef2p10p5p4p3 (sumConsEq coef2p10p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p10p5p5 : classSum 304888344611713860501504000000 beta2 25 8 5 [10, 5, 5] = 5575101158614196306313216000 := by
      have coef2p10p5p5p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [10, 5, 5, 1] = 2661723643435597194854400000 := by
        decide +kernel
      have coef2p10p5p5p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [10, 5, 5, 2] = 3726413100809836072796160000 := by
        decide +kernel
      have coef2p10p5p5p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [10, 5, 5, 3] = -2032588964078092403343360000 := by
        decide +kernel
      have coef2p10p5p5p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [10, 5, 5, 4] = 1219553378446855442006016000 := by
        decide +kernel
      have coef2p10p5p5p5 : classSum 304888344611713860501504000000 beta2 24 3 5 [10, 5, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [10, 5, 5, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [10, 5, 5, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [10, 5, 5, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [10, 5, 5, 4], classSum 304888344611713860501504000000 beta2 24 3 5 [10, 5, 5, 5]] : List ℤ).sum = 5575101158614196306313216000
      refine (sumConsEq coef2p10p5p5p1 (sumConsEq coef2p10p5p5p2 (sumConsEq coef2p10p5p5p3 (sumConsEq coef2p10p5p5p4 (sumConsEq coef2p10p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 12 1 [10, 5, 1], classSum 304888344611713860501504000000 beta2 25 11 2 [10, 5, 2], classSum 304888344611713860501504000000 beta2 25 10 3 [10, 5, 3], classSum 304888344611713860501504000000 beta2 25 9 4 [10, 5, 4], classSum 304888344611713860501504000000 beta2 25 8 5 [10, 5, 5]] : List ℤ).sum = -36015540644450389680193536000
    refine (sumConsEq coef2p10p5p1 (sumConsEq coef2p10p5p2 (sumConsEq coef2p10p5p3 (sumConsEq coef2p10p5p4 (sumConsEq coef2p10p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p10p6 : classSum 304888344611713860501504000000 beta2 26 12 6 [10, 6] = 18299350048619730714624000000 := by
    have coef2p10p6p1 : classSum 304888344611713860501504000000 beta2 25 11 1 [10, 6, 1] = 5858841907233083783798784000 := by
      decide +kernel
    have coef2p10p6p2 : classSum 304888344611713860501504000000 beta2 25 10 2 [10, 6, 2] = 1520719678948588337995776000 := by
      decide +kernel
    have coef2p10p6p3 : classSum 304888344611713860501504000000 beta2 25 9 3 [10, 6, 3] = 3950912014170313209937920000 := by
      have coef2p10p6p3p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [10, 6, 3, 1] = 1750789055615876715479040000 := by
        decide +kernel
      have coef2p10p6p3p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [10, 6, 3, 2] = 807423112797225032908800000 := by
        decide +kernel
      have coef2p10p6p3p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [10, 6, 3, 3] = 1392699845757211461550080000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [10, 6, 3, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [10, 6, 3, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [10, 6, 3, 3]] : List ℤ).sum = 3950912014170313209937920000
      refine (sumConsEq coef2p10p6p3p1 (sumConsEq coef2p10p6p3p2 (sumConsEq coef2p10p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p10p6p4 : classSum 304888344611713860501504000000 beta2 25 8 4 [10, 6, 4] = 2564933692765211842314240000 := by
      have coef2p10p6p4p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [10, 6, 4, 1] = -87841921376638790000640000 := by
        decide +kernel
      have coef2p10p6p4p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [10, 6, 4, 2] = -265542221435549398179840000 := by
        decide +kernel
      have coef2p10p6p4p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [10, 6, 4, 3] = 1806745745847193247416320000 := by
        decide +kernel
      have coef2p10p6p4p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [10, 6, 4, 4] = 1111572089730206783078400000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [10, 6, 4, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [10, 6, 4, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [10, 6, 4, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [10, 6, 4, 4]] : List ℤ).sum = 2564933692765211842314240000
      refine (sumConsEq coef2p10p6p4p1 (sumConsEq coef2p10p6p4p2 (sumConsEq coef2p10p6p4p3 (sumConsEq coef2p10p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p10p6p5 : classSum 304888344611713860501504000000 beta2 25 7 5 [10, 6, 5] = 1016294482039046201671680000 := by
      have coef2p10p6p5p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [10, 6, 5, 1] = -405106272701675360944128000 := by
        decide +kernel
      have coef2p10p6p5p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [10, 6, 5, 2] = 207493456749638599507968000 := by
        decide +kernel
      have coef2p10p6p5p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [10, 6, 5, 3] = 451686436461798311854080000 := by
        decide +kernel
      have coef2p10p6p5p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [10, 6, 5, 4] = 762220861529284651253760000 := by
        decide +kernel
      have coef2p10p6p5p5 : classSum 304888344611713860501504000000 beta2 24 2 5 [10, 6, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [10, 6, 5, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [10, 6, 5, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [10, 6, 5, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [10, 6, 5, 4], classSum 304888344611713860501504000000 beta2 24 2 5 [10, 6, 5, 5]] : List ℤ).sum = 1016294482039046201671680000
      refine (sumConsEq coef2p10p6p5p1 (sumConsEq coef2p10p6p5p2 (sumConsEq coef2p10p6p5p3 (sumConsEq coef2p10p6p5p4 (sumConsEq coef2p10p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p10p6p6 : classSum 304888344611713860501504000000 beta2 25 6 6 [10, 6, 6] = 3387648273463487338905600000 := by
      have coef2p10p6p6p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [10, 6, 6, 1] = -470506704647706574848000000 := by
        decide +kernel
      have coef2p10p6p6p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [10, 6, 6, 2] = 3952256319040735228723200000 := by
        decide +kernel
      have coef2p10p6p6p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [10, 6, 6, 3] = 752810727436330519756800000 := by
        decide +kernel
      have coef2p10p6p6p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [10, 6, 6, 4] = -846912068365871834726400000 := by
        decide +kernel
      have coef2p10p6p6p5 : classSum 304888344611713860501504000000 beta2 24 1 5 [10, 6, 6, 5] = 0 := by
        decide +kernel
      have coef2p10p6p6p6 : classSum 304888344611713860501504000000 beta2 24 0 6 [10, 6, 6, 6] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [10, 6, 6, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [10, 6, 6, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [10, 6, 6, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [10, 6, 6, 4], classSum 304888344611713860501504000000 beta2 24 1 5 [10, 6, 6, 5], classSum 304888344611713860501504000000 beta2 24 0 6 [10, 6, 6, 6]] : List ℤ).sum = 3387648273463487338905600000
      refine (sumConsEq coef2p10p6p6p1 (sumConsEq coef2p10p6p6p2 (sumConsEq coef2p10p6p6p3 (sumConsEq coef2p10p6p6p4 (sumConsEq coef2p10p6p6p5 (sumConsEq coef2p10p6p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 11 1 [10, 6, 1], classSum 304888344611713860501504000000 beta2 25 10 2 [10, 6, 2], classSum 304888344611713860501504000000 beta2 25 9 3 [10, 6, 3], classSum 304888344611713860501504000000 beta2 25 8 4 [10, 6, 4], classSum 304888344611713860501504000000 beta2 25 7 5 [10, 6, 5], classSum 304888344611713860501504000000 beta2 25 6 6 [10, 6, 6]] : List ℤ).sum = 18299350048619730714624000000
    refine (sumConsEq coef2p10p6p1 (sumConsEq coef2p10p6p2 (sumConsEq coef2p10p6p3 (sumConsEq coef2p10p6p4 (sumConsEq coef2p10p6p5 (sumConsEq coef2p10p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p10p7 : classSum 304888344611713860501504000000 beta2 26 11 7 [10, 7] = 39199930021506067778764800000 := by
    have coef2p10p7p1 : classSum 304888344611713860501504000000 beta2 25 10 1 [10, 7, 1] = 38007750050983180694274048000 := by
      decide +kernel
    have coef2p10p7p2 : classSum 304888344611713860501504000000 beta2 25 9 2 [10, 7, 2] = 1003439566715635647037440000 := by
      decide +kernel
    have coef2p10p7p3 : classSum 304888344611713860501504000000 beta2 25 8 3 [10, 7, 3] = 1542589838809266556108800000 := by
      have coef2p10p7p3p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [10, 7, 3, 1] = 730461658965564457451520000 := by
        decide +kernel
      have coef2p10p7p3p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [10, 7, 3, 2] = 158796012818600969011200000 := by
        decide +kernel
      have coef2p10p7p3p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [10, 7, 3, 3] = 653332167025101129646080000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [10, 7, 3, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [10, 7, 3, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [10, 7, 3, 3]] : List ℤ).sum = 1542589838809266556108800000
      refine (sumConsEq coef2p10p7p3p1 (sumConsEq coef2p10p7p3p2 (sumConsEq coef2p10p7p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p10p7p4 : classSum 304888344611713860501504000000 beta2 25 7 4 [10, 7, 4] = 417406662266036832829440000 := by
      have coef2p10p7p4p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [10, 7, 4, 1] = 287345166052706515353600000 := by
        decide +kernel
      have coef2p10p7p4p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [10, 7, 4, 2] = -1352034623426945393295360000 := by
        decide +kernel
      have coef2p10p7p4p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [10, 7, 4, 3] = 665430910858899298713600000 := by
        decide +kernel
      have coef2p10p7p4p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [10, 7, 4, 4] = 816665208781376412057600000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [10, 7, 4, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [10, 7, 4, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [10, 7, 4, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [10, 7, 4, 4]] : List ℤ).sum = 417406662266036832829440000
      refine (sumConsEq coef2p10p7p4p1 (sumConsEq coef2p10p7p4p2 (sumConsEq coef2p10p7p4p3 (sumConsEq coef2p10p7p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p10p7p5 : classSum 304888344611713860501504000000 beta2 25 6 5 [10, 7, 5] = -1045331467240161807433728000 := by
      have coef2p10p7p5p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [10, 7, 5, 1] = -118567689571222056861696000 := by
        decide +kernel
      have coef2p10p7p5p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [10, 7, 5, 2] = -1415553028554385780899840000 := by
        decide +kernel
      have coef2p10p7p5p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [10, 7, 5, 3] = 967899506703853525401600000 := by
        decide +kernel
      have coef2p10p7p5p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [10, 7, 5, 4] = 217777389008367043215360000 := by
        decide +kernel
      have coef2p10p7p5p5 : classSum 304888344611713860501504000000 beta2 24 1 5 [10, 7, 5, 5] = -696887644826774538289152000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [10, 7, 5, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [10, 7, 5, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [10, 7, 5, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [10, 7, 5, 4], classSum 304888344611713860501504000000 beta2 24 1 5 [10, 7, 5, 5]] : List ℤ).sum = -1045331467240161807433728000
      refine (sumConsEq coef2p10p7p5p1 (sumConsEq coef2p10p7p5p2 (sumConsEq coef2p10p7p5p3 (sumConsEq coef2p10p7p5p4 (sumConsEq coef2p10p7p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p10p7p6 : classSum 304888344611713860501504000000 beta2 25 5 6 [10, 7, 6] = -725924630027890144051200000 := by
      decide +kernel
    have coef2p10p7p7 : classSum 304888344611713860501504000000 beta2 25 4 7 [10, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 10 1 [10, 7, 1], classSum 304888344611713860501504000000 beta2 25 9 2 [10, 7, 2], classSum 304888344611713860501504000000 beta2 25 8 3 [10, 7, 3], classSum 304888344611713860501504000000 beta2 25 7 4 [10, 7, 4], classSum 304888344611713860501504000000 beta2 25 6 5 [10, 7, 5], classSum 304888344611713860501504000000 beta2 25 5 6 [10, 7, 6], classSum 304888344611713860501504000000 beta2 25 4 7 [10, 7, 7]] : List ℤ).sum = 39199930021506067778764800000
    refine (sumConsEq coef2p10p7p1 (sumConsEq coef2p10p7p2 (sumConsEq coef2p10p7p3 (sumConsEq coef2p10p7p4 (sumConsEq coef2p10p7p5 (sumConsEq coef2p10p7p6 (sumConsEq coef2p10p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p10p8 : classSum 304888344611713860501504000000 beta2 26 10 8 [10, 8] = 7622208615292846512537600000 := by
    have coef2p10p8p1 : classSum 304888344611713860501504000000 beta2 25 9 1 [10, 8, 1] = -1693824136731743669452800000 := by
      decide +kernel
    have coef2p10p8p2 : classSum 304888344611713860501504000000 beta2 25 8 2 [10, 8, 2] = 7579863011874552920801280000 := by
      decide +kernel
    have coef2p10p8p3 : classSum 304888344611713860501504000000 beta2 25 7 3 [10, 8, 3] = 2371353791424441137233920000 := by
      decide +kernel
    have coef2p10p8p4 : classSum 304888344611713860501504000000 beta2 25 6 4 [10, 8, 4] = 0 := by
      have coef2p10p8p4p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [10, 8, 4, 1] = 0 := by
        decide +kernel
      have coef2p10p8p4p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [10, 8, 4, 2] = 635184051274403876044800000 := by
        decide +kernel
      have coef2p10p8p4p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [10, 8, 4, 3] = -635184051274403876044800000 := by
        decide +kernel
      have coef2p10p8p4p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [10, 8, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [10, 8, 4, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [10, 8, 4, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [10, 8, 4, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [10, 8, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p10p8p4p1 (sumConsEq coef2p10p8p4p2 (sumConsEq coef2p10p8p4p3 (sumConsEq coef2p10p8p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p10p8p5 : classSum 304888344611713860501504000000 beta2 25 5 5 [10, 8, 5] = 0 := by
      decide +kernel
    have coef2p10p8p6 : classSum 304888344611713860501504000000 beta2 25 4 6 [10, 8, 6] = -635184051274403876044800000 := by
      decide +kernel
    have coef2p10p8p7 : classSum 304888344611713860501504000000 beta2 25 3 7 [10, 8, 7] = 0 := by
      decide +kernel
    have coef2p10p8p8 : classSum 304888344611713860501504000000 beta2 25 2 8 [10, 8, 8] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 9 1 [10, 8, 1], classSum 304888344611713860501504000000 beta2 25 8 2 [10, 8, 2], classSum 304888344611713860501504000000 beta2 25 7 3 [10, 8, 3], classSum 304888344611713860501504000000 beta2 25 6 4 [10, 8, 4], classSum 304888344611713860501504000000 beta2 25 5 5 [10, 8, 5], classSum 304888344611713860501504000000 beta2 25 4 6 [10, 8, 6], classSum 304888344611713860501504000000 beta2 25 3 7 [10, 8, 7], classSum 304888344611713860501504000000 beta2 25 2 8 [10, 8, 8]] : List ℤ).sum = 7622208615292846512537600000
    refine (sumConsEq coef2p10p8p1 (sumConsEq coef2p10p8p2 (sumConsEq coef2p10p8p3 (sumConsEq coef2p10p8p4 (sumConsEq coef2p10p8p5 (sumConsEq coef2p10p8p6 (sumConsEq coef2p10p8p7 (sumConsEq coef2p10p8p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
    decide
  have coef2p10p9 : classSum 304888344611713860501504000000 beta2 26 9 9 [10, 9] = 3387648273463487338905600000 := by
    have coef2p10p9p1 : classSum 304888344611713860501504000000 beta2 25 8 1 [10, 9, 1] = 2568966607376477898670080000 := by
      decide +kernel
    have coef2p10p9p2 : classSum 304888344611713860501504000000 beta2 25 7 2 [10, 9, 2] = 366995229625211128381440000 := by
      decide +kernel
    have coef2p10p9p3 : classSum 304888344611713860501504000000 beta2 25 6 3 [10, 9, 3] = -225843218230899155927040000 := by
      decide +kernel
    have coef2p10p9p4 : classSum 304888344611713860501504000000 beta2 25 5 4 [10, 9, 4] = 0 := by
      decide +kernel
    have coef2p10p9p5 : classSum 304888344611713860501504000000 beta2 25 4 5 [10, 9, 5] = 677529654692697467781120000 := by
      decide +kernel
    have coef2p10p9p6 : classSum 304888344611713860501504000000 beta2 25 3 6 [10, 9, 6] = 0 := by
      decide +kernel
    have coef2p10p9p7 : classSum 304888344611713860501504000000 beta2 25 2 7 [10, 9, 7] = 0 := by
      decide +kernel
    have coef2p10p9p8 : classSum 304888344611713860501504000000 beta2 25 1 8 [10, 9, 8] = 0 := by
      decide +kernel
    have coef2p10p9p9 : classSum 304888344611713860501504000000 beta2 25 0 9 [10, 9, 9] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 8 1 [10, 9, 1], classSum 304888344611713860501504000000 beta2 25 7 2 [10, 9, 2], classSum 304888344611713860501504000000 beta2 25 6 3 [10, 9, 3], classSum 304888344611713860501504000000 beta2 25 5 4 [10, 9, 4], classSum 304888344611713860501504000000 beta2 25 4 5 [10, 9, 5], classSum 304888344611713860501504000000 beta2 25 3 6 [10, 9, 6], classSum 304888344611713860501504000000 beta2 25 2 7 [10, 9, 7], classSum 304888344611713860501504000000 beta2 25 1 8 [10, 9, 8], classSum 304888344611713860501504000000 beta2 25 0 9 [10, 9, 9]] : List ℤ).sum = 3387648273463487338905600000
    refine (sumConsEq coef2p10p9p1 (sumConsEq coef2p10p9p2 (sumConsEq coef2p10p9p3 (sumConsEq coef2p10p9p4 (sumConsEq coef2p10p9p5 (sumConsEq coef2p10p9p6 (sumConsEq coef2p10p9p7 (sumConsEq coef2p10p9p8 (sumConsEq coef2p10p9p9 (show ([] : List ℤ).sum = [].sum from rfl)))))))))).trans ?_
    decide
  have coef2p10p10 : classSum 304888344611713860501504000000 beta2 26 8 10 [10, 10] = 0 := by
    have coef2p10p10p1 : classSum 304888344611713860501504000000 beta2 25 7 1 [10, 10, 1] = 0 := by
      decide +kernel
    have coef2p10p10p2 : classSum 304888344611713860501504000000 beta2 25 6 2 [10, 10, 2] = 0 := by
      decide +kernel
    have coef2p10p10p3 : classSum 304888344611713860501504000000 beta2 25 5 3 [10, 10, 3] = 0 := by
      decide +kernel
    have coef2p10p10p4 : classSum 304888344611713860501504000000 beta2 25 4 4 [10, 10, 4] = 0 := by
      decide +kernel
    have coef2p10p10p5 : classSum 304888344611713860501504000000 beta2 25 3 5 [10, 10, 5] = 0 := by
      decide +kernel
    have coef2p10p10p6 : classSum 304888344611713860501504000000 beta2 25 2 6 [10, 10, 6] = 0 := by
      decide +kernel
    have coef2p10p10p7 : classSum 304888344611713860501504000000 beta2 25 1 7 [10, 10, 7] = 0 := by
      decide +kernel
    have coef2p10p10p8 : classSum 304888344611713860501504000000 beta2 25 0 8 [10, 10, 8] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 7 1 [10, 10, 1], classSum 304888344611713860501504000000 beta2 25 6 2 [10, 10, 2], classSum 304888344611713860501504000000 beta2 25 5 3 [10, 10, 3], classSum 304888344611713860501504000000 beta2 25 4 4 [10, 10, 4], classSum 304888344611713860501504000000 beta2 25 3 5 [10, 10, 5], classSum 304888344611713860501504000000 beta2 25 2 6 [10, 10, 6], classSum 304888344611713860501504000000 beta2 25 1 7 [10, 10, 7], classSum 304888344611713860501504000000 beta2 25 0 8 [10, 10, 8]] : List ℤ).sum = 0
    refine (sumConsEq coef2p10p10p1 (sumConsEq coef2p10p10p2 (sumConsEq coef2p10p10p3 (sumConsEq coef2p10p10p4 (sumConsEq coef2p10p10p5 (sumConsEq coef2p10p10p6 (sumConsEq coef2p10p10p7 (sumConsEq coef2p10p10p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 17 1 [10, 1], classSum 304888344611713860501504000000 beta2 26 16 2 [10, 2], classSum 304888344611713860501504000000 beta2 26 15 3 [10, 3], classSum 304888344611713860501504000000 beta2 26 14 4 [10, 4], classSum 304888344611713860501504000000 beta2 26 13 5 [10, 5], classSum 304888344611713860501504000000 beta2 26 12 6 [10, 6], classSum 304888344611713860501504000000 beta2 26 11 7 [10, 7], classSum 304888344611713860501504000000 beta2 26 10 8 [10, 8], classSum 304888344611713860501504000000 beta2 26 9 9 [10, 9], classSum 304888344611713860501504000000 beta2 26 8 10 [10, 10]] : List ℤ).sum = -3719637804262909098118348800000
  refine (sumConsEq coef2p10p1 (sumConsEq coef2p10p2 (sumConsEq coef2p10p3 (sumConsEq coef2p10p4 (sumConsEq coef2p10p5 (sumConsEq coef2p10p6 (sumConsEq coef2p10p7 (sumConsEq coef2p10p8 (sumConsEq coef2p10p9 (sumConsEq coef2p10p10 (show ([] : List ℤ).sum = [].sum from rfl))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p11 :
    classSum 304888344611713860501504000000 beta2 27 17 11 [11] = 304888344611713860501504000000 := by
  have coef2p11p1 : classSum 304888344611713860501504000000 beta2 26 16 1 [11, 1] = 263312705811130213587148800000 := by
    decide +kernel
  have coef2p11p2 : classSum 304888344611713860501504000000 beta2 26 15 2 [11, 2] = 6476144157698923253145600000 := by
    decide +kernel
  have coef2p11p3 : classSum 304888344611713860501504000000 beta2 26 14 3 [11, 3] = 5625304835047774971494400000 := by
    have coef2p11p3p1 : classSum 304888344611713860501504000000 beta2 25 13 1 [11, 3, 1] = 3644466516417027177676800000 := by
      decide +kernel
    have coef2p11p3p2 : classSum 304888344611713860501504000000 beta2 25 12 2 [11, 3, 2] = -316089866785783394304000000 := by
      decide +kernel
    have coef2p11p3p3 : classSum 304888344611713860501504000000 beta2 25 11 3 [11, 3, 3] = 2296928185416531188121600000 := by
      have coef2p11p3p3p1 : classSum 304888344611713860501504000000 beta2 24 10 1 [11, 3, 3, 1] = 1541889680022588421324800000 := by
        decide +kernel
      have coef2p11p3p3p2 : classSum 304888344611713860501504000000 beta2 24 9 2 [11, 3, 3, 2] = -14881556756849810227200000 := by
        decide +kernel
      have coef2p11p3p3p3 : classSum 304888344611713860501504000000 beta2 24 8 3 [11, 3, 3, 3] = 769920062150792577024000000 := by
        have coef2p11p3p3p3p1 : classSum 304888344611713860501504000000 beta2 23 7 1 [11, 3, 3, 3, 1] = 1248268545209294261452800000 := by
          decide +kernel
        have coef2p11p3p3p3p2 : classSum 304888344611713860501504000000 beta2 23 6 2 [11, 3, 3, 3, 2] = 1916958376966186332979200000 := by
          decide +kernel
        have coef2p11p3p3p3p3 : classSum 304888344611713860501504000000 beta2 23 5 3 [11, 3, 3, 3, 3] = -2395306860024688017408000000 := by
          decide +kernel
        change ([classSum 304888344611713860501504000000 beta2 23 7 1 [11, 3, 3, 3, 1], classSum 304888344611713860501504000000 beta2 23 6 2 [11, 3, 3, 3, 2], classSum 304888344611713860501504000000 beta2 23 5 3 [11, 3, 3, 3, 3]] : List ℤ).sum = 769920062150792577024000000
        refine (sumConsEq coef2p11p3p3p3p1 (sumConsEq coef2p11p3p3p3p2 (sumConsEq coef2p11p3p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
        decide
      change ([classSum 304888344611713860501504000000 beta2 24 10 1 [11, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 9 2 [11, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 8 3 [11, 3, 3, 3]] : List ℤ).sum = 2296928185416531188121600000
      refine (sumConsEq coef2p11p3p3p1 (sumConsEq coef2p11p3p3p2 (sumConsEq coef2p11p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 13 1 [11, 3, 1], classSum 304888344611713860501504000000 beta2 25 12 2 [11, 3, 2], classSum 304888344611713860501504000000 beta2 25 11 3 [11, 3, 3]] : List ℤ).sum = 5625304835047774971494400000
    refine (sumConsEq coef2p11p3p1 (sumConsEq coef2p11p3p2 (sumConsEq coef2p11p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p11p4 : classSum 304888344611713860501504000000 beta2 26 13 4 [11, 4] = 1493094977671001319014400000 := by
    have coef2p11p4p1 : classSum 304888344611713860501504000000 beta2 25 12 1 [11, 4, 1] = 8590528217268706918809600000 := by
      decide +kernel
    have coef2p11p4p2 : classSum 304888344611713860501504000000 beta2 25 11 2 [11, 4, 2] = -4462901217404735603097600000 := by
      decide +kernel
    have coef2p11p4p3 : classSum 304888344611713860501504000000 beta2 25 10 3 [11, 4, 3] = -1306419914982852801331200000 := by
      have coef2p11p4p3p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [11, 4, 3, 1] = 91351626421859912908800000 := by
        decide +kernel
      have coef2p11p4p3p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [11, 4, 3, 2] = 68742862692035051520000000 := by
        decide +kernel
      have coef2p11p4p3p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [11, 4, 3, 3] = -1466514404096747765760000000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [11, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [11, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [11, 4, 3, 3]] : List ℤ).sum = -1306419914982852801331200000
      refine (sumConsEq coef2p11p4p3p1 (sumConsEq coef2p11p4p3p2 (sumConsEq coef2p11p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p11p4p4 : classSum 304888344611713860501504000000 beta2 25 9 4 [11, 4, 4] = -1328112107210117195366400000 := by
      have coef2p11p4p4p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [11, 4, 4, 1] = -1948860157319193710592000000 := by
        decide +kernel
      have coef2p11p4p4p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [11, 4, 4, 2] = 1467660118474948349952000000 := by
        decide +kernel
      have coef2p11p4p4p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [11, 4, 4, 3] = -846912068365871834726400000 := by
        decide +kernel
      have coef2p11p4p4p4 : classSum 304888344611713860501504000000 beta2 24 5 4 [11, 4, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [11, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [11, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [11, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 5 4 [11, 4, 4, 4]] : List ℤ).sum = -1328112107210117195366400000
      refine (sumConsEq coef2p11p4p4p1 (sumConsEq coef2p11p4p4p2 (sumConsEq coef2p11p4p4p3 (sumConsEq coef2p11p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 12 1 [11, 4, 1], classSum 304888344611713860501504000000 beta2 25 11 2 [11, 4, 2], classSum 304888344611713860501504000000 beta2 25 10 3 [11, 4, 3], classSum 304888344611713860501504000000 beta2 25 9 4 [11, 4, 4]] : List ℤ).sum = 1493094977671001319014400000
    refine (sumConsEq coef2p11p4p1 (sumConsEq coef2p11p4p2 (sumConsEq coef2p11p4p3 (sumConsEq coef2p11p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p11p5 : classSum 304888344611713860501504000000 beta2 26 12 5 [11, 5] = 15937345286521406344396800000 := by
    have coef2p11p5p1 : classSum 304888344611713860501504000000 beta2 25 11 1 [11, 5, 1] = 19630211870337529312051200000 := by
      decide +kernel
    have coef2p11p5p2 : classSum 304888344611713860501504000000 beta2 25 10 2 [11, 5, 2] = -1614082416008983009689600000 := by
      decide +kernel
    have coef2p11p5p3 : classSum 304888344611713860501504000000 beta2 25 9 3 [11, 5, 3] = -1905552153823211628134400000 := by
      have coef2p11p5p3p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [11, 5, 3, 1] = 261910306856653546291200000 := by
        decide +kernel
      have coef2p11p5p3p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [11, 5, 3, 2] = -319654311517962989568000000 := by
        decide +kernel
      have coef2p11p5p3p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [11, 5, 3, 3] = -1847808149161902184857600000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [11, 5, 3, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [11, 5, 3, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [11, 5, 3, 3]] : List ℤ).sum = -1905552153823211628134400000
      refine (sumConsEq coef2p11p5p3p1 (sumConsEq coef2p11p5p3p2 (sumConsEq coef2p11p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p11p5p4 : classSum 304888344611713860501504000000 beta2 25 8 4 [11, 5, 4] = -173232013983928329830400000 := by
      have coef2p11p5p4p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [11, 5, 4, 1] = 317592025637201938022400000 := by
        decide +kernel
      have coef2p11p5p4p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [11, 5, 4, 2] = -317592025637201938022400000 := by
        decide +kernel
      have coef2p11p5p4p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [11, 5, 4, 3] = -346464027967856659660800000 := by
        decide +kernel
      have coef2p11p5p4p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [11, 5, 4, 4] = 173232013983928329830400000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [11, 5, 4, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [11, 5, 4, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [11, 5, 4, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [11, 5, 4, 4]] : List ℤ).sum = -173232013983928329830400000
      refine (sumConsEq coef2p11p5p4p1 (sumConsEq coef2p11p5p4p2 (sumConsEq coef2p11p5p4p3 (sumConsEq coef2p11p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p11p5p5 : classSum 304888344611713860501504000000 beta2 25 7 5 [11, 5, 5] = 0 := by
      have coef2p11p5p5p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [11, 5, 5, 1] = 0 := by
        decide +kernel
      have coef2p11p5p5p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [11, 5, 5, 2] = 0 := by
        decide +kernel
      have coef2p11p5p5p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [11, 5, 5, 3] = 0 := by
        decide +kernel
      have coef2p11p5p5p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [11, 5, 5, 4] = 0 := by
        decide +kernel
      have coef2p11p5p5p5 : classSum 304888344611713860501504000000 beta2 24 2 5 [11, 5, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [11, 5, 5, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [11, 5, 5, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [11, 5, 5, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [11, 5, 5, 4], classSum 304888344611713860501504000000 beta2 24 2 5 [11, 5, 5, 5]] : List ℤ).sum = 0
      refine (sumConsEq coef2p11p5p5p1 (sumConsEq coef2p11p5p5p2 (sumConsEq coef2p11p5p5p3 (sumConsEq coef2p11p5p5p4 (sumConsEq coef2p11p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 11 1 [11, 5, 1], classSum 304888344611713860501504000000 beta2 25 10 2 [11, 5, 2], classSum 304888344611713860501504000000 beta2 25 9 3 [11, 5, 3], classSum 304888344611713860501504000000 beta2 25 8 4 [11, 5, 4], classSum 304888344611713860501504000000 beta2 25 7 5 [11, 5, 5]] : List ℤ).sum = 15937345286521406344396800000
    refine (sumConsEq coef2p11p5p1 (sumConsEq coef2p11p5p2 (sumConsEq coef2p11p5p3 (sumConsEq coef2p11p5p4 (sumConsEq coef2p11p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p11p6 : classSum 304888344611713860501504000000 beta2 26 11 6 [11, 6] = 4619520372904755462144000000 := by
    have coef2p11p6p1 : classSum 304888344611713860501504000000 beta2 25 10 1 [11, 6, 1] = 2620134211506915988684800000 := by
      decide +kernel
    have coef2p11p6p2 : classSum 304888344611713860501504000000 beta2 25 9 2 [11, 6, 2] = 3924186316774820916019200000 := by
      decide +kernel
    have coef2p11p6p3 : classSum 304888344611713860501504000000 beta2 25 8 3 [11, 6, 3] = -481200038844245360640000000 := by
      have coef2p11p6p3p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [11, 6, 3, 1] = -707364057101040680140800000 := by
        decide +kernel
      have coef2p11p6p3p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [11, 6, 3, 2] = 226164018256795319500800000 := by
        decide +kernel
      have coef2p11p6p3p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [11, 6, 3, 3] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [11, 6, 3, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [11, 6, 3, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [11, 6, 3, 3]] : List ℤ).sum = -481200038844245360640000000
      refine (sumConsEq coef2p11p6p3p1 (sumConsEq coef2p11p6p3p2 (sumConsEq coef2p11p6p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p11p6p4 : classSum 304888344611713860501504000000 beta2 25 7 4 [11, 6, 4] = -1443600116532736081920000000 := by
      have coef2p11p6p4p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [11, 6, 4, 1] = -2021040163145830514688000000 := by
        decide +kernel
      have coef2p11p6p4p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [11, 6, 4, 2] = -288720023306547216384000000 := by
        decide +kernel
      have coef2p11p6p4p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [11, 6, 4, 3] = 577440046613094432768000000 := by
        decide +kernel
      have coef2p11p6p4p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [11, 6, 4, 4] = 288720023306547216384000000 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [11, 6, 4, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [11, 6, 4, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [11, 6, 4, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [11, 6, 4, 4]] : List ℤ).sum = -1443600116532736081920000000
      refine (sumConsEq coef2p11p6p4p1 (sumConsEq coef2p11p6p4p2 (sumConsEq coef2p11p6p4p3 (sumConsEq coef2p11p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p11p6p5 : classSum 304888344611713860501504000000 beta2 25 6 5 [11, 6, 5] = 0 := by
      have coef2p11p6p5p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [11, 6, 5, 1] = -153984012430158515404800000 := by
        decide +kernel
      have coef2p11p6p5p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [11, 6, 5, 2] = 153984012430158515404800000 := by
        decide +kernel
      have coef2p11p6p5p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [11, 6, 5, 3] = 0 := by
        decide +kernel
      have coef2p11p6p5p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [11, 6, 5, 4] = 0 := by
        decide +kernel
      have coef2p11p6p5p5 : classSum 304888344611713860501504000000 beta2 24 1 5 [11, 6, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [11, 6, 5, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [11, 6, 5, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [11, 6, 5, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [11, 6, 5, 4], classSum 304888344611713860501504000000 beta2 24 1 5 [11, 6, 5, 5]] : List ℤ).sum = 0
      refine (sumConsEq coef2p11p6p5p1 (sumConsEq coef2p11p6p5p2 (sumConsEq coef2p11p6p5p3 (sumConsEq coef2p11p6p5p4 (sumConsEq coef2p11p6p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    have coef2p11p6p6 : classSum 304888344611713860501504000000 beta2 25 5 6 [11, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 10 1 [11, 6, 1], classSum 304888344611713860501504000000 beta2 25 9 2 [11, 6, 2], classSum 304888344611713860501504000000 beta2 25 8 3 [11, 6, 3], classSum 304888344611713860501504000000 beta2 25 7 4 [11, 6, 4], classSum 304888344611713860501504000000 beta2 25 6 5 [11, 6, 5], classSum 304888344611713860501504000000 beta2 25 5 6 [11, 6, 6]] : List ℤ).sum = 4619520372904755462144000000
    refine (sumConsEq coef2p11p6p1 (sumConsEq coef2p11p6p2 (sumConsEq coef2p11p6p3 (sumConsEq coef2p11p6p4 (sumConsEq coef2p11p6p5 (sumConsEq coef2p11p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p11p7 : classSum 304888344611713860501504000000 beta2 26 10 7 [11, 7] = 3959588891061218967552000000 := by
    have coef2p11p7p1 : classSum 304888344611713860501504000000 beta2 25 9 1 [11, 7, 1] = -3753360302985113812992000000 := by
      decide +kernel
    have coef2p11p7p2 : classSum 304888344611713860501504000000 beta2 25 8 2 [11, 7, 2] = 4743257525750418554880000000 := by
      decide +kernel
    have coef2p11p7p3 : classSum 304888344611713860501504000000 beta2 25 7 3 [11, 7, 3] = 1979794445530609483776000000 := by
      decide +kernel
    have coef2p11p7p4 : classSum 304888344611713860501504000000 beta2 25 6 4 [11, 7, 4] = 989897222765304741888000000 := by
      have coef2p11p7p4p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [11, 7, 4, 1] = 604937191689908453376000000 := by
        decide +kernel
      have coef2p11p7p4p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [11, 7, 4, 2] = 164982870460884123648000000 := by
        decide +kernel
      have coef2p11p7p4p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [11, 7, 4, 3] = 219977160614512164864000000 := by
        decide +kernel
      have coef2p11p7p4p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [11, 7, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [11, 7, 4, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [11, 7, 4, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [11, 7, 4, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [11, 7, 4, 4]] : List ℤ).sum = 989897222765304741888000000
      refine (sumConsEq coef2p11p7p4p1 (sumConsEq coef2p11p7p4p2 (sumConsEq coef2p11p7p4p3 (sumConsEq coef2p11p7p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p11p7p5 : classSum 304888344611713860501504000000 beta2 25 5 5 [11, 7, 5] = 0 := by
      decide +kernel
    have coef2p11p7p6 : classSum 304888344611713860501504000000 beta2 25 4 6 [11, 7, 6] = 0 := by
      decide +kernel
    have coef2p11p7p7 : classSum 304888344611713860501504000000 beta2 25 3 7 [11, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 9 1 [11, 7, 1], classSum 304888344611713860501504000000 beta2 25 8 2 [11, 7, 2], classSum 304888344611713860501504000000 beta2 25 7 3 [11, 7, 3], classSum 304888344611713860501504000000 beta2 25 6 4 [11, 7, 4], classSum 304888344611713860501504000000 beta2 25 5 5 [11, 7, 5], classSum 304888344611713860501504000000 beta2 25 4 6 [11, 7, 6], classSum 304888344611713860501504000000 beta2 25 3 7 [11, 7, 7]] : List ℤ).sum = 3959588891061218967552000000
    refine (sumConsEq coef2p11p7p1 (sumConsEq coef2p11p7p2 (sumConsEq coef2p11p7p3 (sumConsEq coef2p11p7p4 (sumConsEq coef2p11p7p5 (sumConsEq coef2p11p7p6 (sumConsEq coef2p11p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p11p8 : classSum 304888344611713860501504000000 beta2 26 9 8 [11, 8] = 3464640279678566596608000000 := by
    have coef2p11p8p1 : classSum 304888344611713860501504000000 beta2 25 8 1 [11, 8, 1] = 2627352212089579669094400000 := by
      decide +kernel
    have coef2p11p8p2 : classSum 304888344611713860501504000000 beta2 25 7 2 [11, 8, 2] = 375336030298511381299200000 := by
      decide +kernel
    have coef2p11p8p3 : classSum 304888344611713860501504000000 beta2 25 6 3 [11, 8, 3] = -230976018645237773107200000 := by
      decide +kernel
    have coef2p11p8p4 : classSum 304888344611713860501504000000 beta2 25 5 4 [11, 8, 4] = 0 := by
      decide +kernel
    have coef2p11p8p5 : classSum 304888344611713860501504000000 beta2 25 4 5 [11, 8, 5] = 692928055935713319321600000 := by
      decide +kernel
    have coef2p11p8p6 : classSum 304888344611713860501504000000 beta2 25 3 6 [11, 8, 6] = 0 := by
      decide +kernel
    have coef2p11p8p7 : classSum 304888344611713860501504000000 beta2 25 2 7 [11, 8, 7] = 0 := by
      decide +kernel
    have coef2p11p8p8 : classSum 304888344611713860501504000000 beta2 25 1 8 [11, 8, 8] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 8 1 [11, 8, 1], classSum 304888344611713860501504000000 beta2 25 7 2 [11, 8, 2], classSum 304888344611713860501504000000 beta2 25 6 3 [11, 8, 3], classSum 304888344611713860501504000000 beta2 25 5 4 [11, 8, 4], classSum 304888344611713860501504000000 beta2 25 4 5 [11, 8, 5], classSum 304888344611713860501504000000 beta2 25 3 6 [11, 8, 6], classSum 304888344611713860501504000000 beta2 25 2 7 [11, 8, 7], classSum 304888344611713860501504000000 beta2 25 1 8 [11, 8, 8]] : List ℤ).sum = 3464640279678566596608000000
    refine (sumConsEq coef2p11p8p1 (sumConsEq coef2p11p8p2 (sumConsEq coef2p11p8p3 (sumConsEq coef2p11p8p4 (sumConsEq coef2p11p8p5 (sumConsEq coef2p11p8p6 (sumConsEq coef2p11p8p7 (sumConsEq coef2p11p8p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
    decide
  have coef2p11p9 : classSum 304888344611713860501504000000 beta2 26 8 9 [11, 9] = 0 := by
    have coef2p11p9p1 : classSum 304888344611713860501504000000 beta2 25 7 1 [11, 9, 1] = 0 := by
      decide +kernel
    have coef2p11p9p2 : classSum 304888344611713860501504000000 beta2 25 6 2 [11, 9, 2] = 0 := by
      decide +kernel
    have coef2p11p9p3 : classSum 304888344611713860501504000000 beta2 25 5 3 [11, 9, 3] = 0 := by
      decide +kernel
    have coef2p11p9p4 : classSum 304888344611713860501504000000 beta2 25 4 4 [11, 9, 4] = 0 := by
      decide +kernel
    have coef2p11p9p5 : classSum 304888344611713860501504000000 beta2 25 3 5 [11, 9, 5] = 0 := by
      decide +kernel
    have coef2p11p9p6 : classSum 304888344611713860501504000000 beta2 25 2 6 [11, 9, 6] = 0 := by
      decide +kernel
    have coef2p11p9p7 : classSum 304888344611713860501504000000 beta2 25 1 7 [11, 9, 7] = 0 := by
      decide +kernel
    have coef2p11p9p8 : classSum 304888344611713860501504000000 beta2 25 0 8 [11, 9, 8] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 7 1 [11, 9, 1], classSum 304888344611713860501504000000 beta2 25 6 2 [11, 9, 2], classSum 304888344611713860501504000000 beta2 25 5 3 [11, 9, 3], classSum 304888344611713860501504000000 beta2 25 4 4 [11, 9, 4], classSum 304888344611713860501504000000 beta2 25 3 5 [11, 9, 5], classSum 304888344611713860501504000000 beta2 25 2 6 [11, 9, 6], classSum 304888344611713860501504000000 beta2 25 1 7 [11, 9, 7], classSum 304888344611713860501504000000 beta2 25 0 8 [11, 9, 8]] : List ℤ).sum = 0
    refine (sumConsEq coef2p11p9p1 (sumConsEq coef2p11p9p2 (sumConsEq coef2p11p9p3 (sumConsEq coef2p11p9p4 (sumConsEq coef2p11p9p5 (sumConsEq coef2p11p9p6 (sumConsEq coef2p11p9p7 (sumConsEq coef2p11p9p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
    decide
  have coef2p11p10 : classSum 304888344611713860501504000000 beta2 26 7 10 [11, 10] = 0 := by
    have coef2p11p10p1 : classSum 304888344611713860501504000000 beta2 25 6 1 [11, 10, 1] = 0 := by
      decide +kernel
    have coef2p11p10p2 : classSum 304888344611713860501504000000 beta2 25 5 2 [11, 10, 2] = 0 := by
      decide +kernel
    have coef2p11p10p3 : classSum 304888344611713860501504000000 beta2 25 4 3 [11, 10, 3] = 0 := by
      decide +kernel
    have coef2p11p10p4 : classSum 304888344611713860501504000000 beta2 25 3 4 [11, 10, 4] = 0 := by
      decide +kernel
    have coef2p11p10p5 : classSum 304888344611713860501504000000 beta2 25 2 5 [11, 10, 5] = 0 := by
      decide +kernel
    have coef2p11p10p6 : classSum 304888344611713860501504000000 beta2 25 1 6 [11, 10, 6] = 0 := by
      decide +kernel
    have coef2p11p10p7 : classSum 304888344611713860501504000000 beta2 25 0 7 [11, 10, 7] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 6 1 [11, 10, 1], classSum 304888344611713860501504000000 beta2 25 5 2 [11, 10, 2], classSum 304888344611713860501504000000 beta2 25 4 3 [11, 10, 3], classSum 304888344611713860501504000000 beta2 25 3 4 [11, 10, 4], classSum 304888344611713860501504000000 beta2 25 2 5 [11, 10, 5], classSum 304888344611713860501504000000 beta2 25 1 6 [11, 10, 6], classSum 304888344611713860501504000000 beta2 25 0 7 [11, 10, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef2p11p10p1 (sumConsEq coef2p11p10p2 (sumConsEq coef2p11p10p3 (sumConsEq coef2p11p10p4 (sumConsEq coef2p11p10p5 (sumConsEq coef2p11p10p6 (sumConsEq coef2p11p10p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p11p11 : classSum 304888344611713860501504000000 beta2 26 6 11 [11, 11] = 0 := by
    have coef2p11p11p1 : classSum 304888344611713860501504000000 beta2 25 5 1 [11, 11, 1] = 0 := by
      decide +kernel
    have coef2p11p11p2 : classSum 304888344611713860501504000000 beta2 25 4 2 [11, 11, 2] = 0 := by
      decide +kernel
    have coef2p11p11p3 : classSum 304888344611713860501504000000 beta2 25 3 3 [11, 11, 3] = 0 := by
      decide +kernel
    have coef2p11p11p4 : classSum 304888344611713860501504000000 beta2 25 2 4 [11, 11, 4] = 0 := by
      decide +kernel
    have coef2p11p11p5 : classSum 304888344611713860501504000000 beta2 25 1 5 [11, 11, 5] = 0 := by
      decide +kernel
    have coef2p11p11p6 : classSum 304888344611713860501504000000 beta2 25 0 6 [11, 11, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 5 1 [11, 11, 1], classSum 304888344611713860501504000000 beta2 25 4 2 [11, 11, 2], classSum 304888344611713860501504000000 beta2 25 3 3 [11, 11, 3], classSum 304888344611713860501504000000 beta2 25 2 4 [11, 11, 4], classSum 304888344611713860501504000000 beta2 25 1 5 [11, 11, 5], classSum 304888344611713860501504000000 beta2 25 0 6 [11, 11, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p11p11p1 (sumConsEq coef2p11p11p2 (sumConsEq coef2p11p11p3 (sumConsEq coef2p11p11p4 (sumConsEq coef2p11p11p5 (sumConsEq coef2p11p11p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  change ([classSum 304888344611713860501504000000 beta2 26 16 1 [11, 1], classSum 304888344611713860501504000000 beta2 26 15 2 [11, 2], classSum 304888344611713860501504000000 beta2 26 14 3 [11, 3], classSum 304888344611713860501504000000 beta2 26 13 4 [11, 4], classSum 304888344611713860501504000000 beta2 26 12 5 [11, 5], classSum 304888344611713860501504000000 beta2 26 11 6 [11, 6], classSum 304888344611713860501504000000 beta2 26 10 7 [11, 7], classSum 304888344611713860501504000000 beta2 26 9 8 [11, 8], classSum 304888344611713860501504000000 beta2 26 8 9 [11, 9], classSum 304888344611713860501504000000 beta2 26 7 10 [11, 10], classSum 304888344611713860501504000000 beta2 26 6 11 [11, 11]] : List ℤ).sum = 304888344611713860501504000000
  refine (sumConsEq coef2p11p1 (sumConsEq coef2p11p2 (sumConsEq coef2p11p3 (sumConsEq coef2p11p4 (sumConsEq coef2p11p5 (sumConsEq coef2p11p6 (sumConsEq coef2p11p7 (sumConsEq coef2p11p8 (sumConsEq coef2p11p9 (sumConsEq coef2p11p10 (sumConsEq coef2p11p11 (show ([] : List ℤ).sum = [].sum from rfl)))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p12 :
    classSum 304888344611713860501504000000 beta2 27 16 12 [12] = 0 := by
  have coef2p12p1 : classSum 304888344611713860501504000000 beta2 26 15 1 [12, 1] = 0 := by
    decide +kernel
  have coef2p12p2 : classSum 304888344611713860501504000000 beta2 26 14 2 [12, 2] = 0 := by
    decide +kernel
  have coef2p12p3 : classSum 304888344611713860501504000000 beta2 26 13 3 [12, 3] = 0 := by
    have coef2p12p3p1 : classSum 304888344611713860501504000000 beta2 25 12 1 [12, 3, 1] = 0 := by
      decide +kernel
    have coef2p12p3p2 : classSum 304888344611713860501504000000 beta2 25 11 2 [12, 3, 2] = 0 := by
      decide +kernel
    have coef2p12p3p3 : classSum 304888344611713860501504000000 beta2 25 10 3 [12, 3, 3] = 0 := by
      have coef2p12p3p3p1 : classSum 304888344611713860501504000000 beta2 24 9 1 [12, 3, 3, 1] = 0 := by
        decide +kernel
      have coef2p12p3p3p2 : classSum 304888344611713860501504000000 beta2 24 8 2 [12, 3, 3, 2] = 0 := by
        decide +kernel
      have coef2p12p3p3p3 : classSum 304888344611713860501504000000 beta2 24 7 3 [12, 3, 3, 3] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 9 1 [12, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 8 2 [12, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 7 3 [12, 3, 3, 3]] : List ℤ).sum = 0
      refine (sumConsEq coef2p12p3p3p1 (sumConsEq coef2p12p3p3p2 (sumConsEq coef2p12p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 12 1 [12, 3, 1], classSum 304888344611713860501504000000 beta2 25 11 2 [12, 3, 2], classSum 304888344611713860501504000000 beta2 25 10 3 [12, 3, 3]] : List ℤ).sum = 0
    refine (sumConsEq coef2p12p3p1 (sumConsEq coef2p12p3p2 (sumConsEq coef2p12p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p12p4 : classSum 304888344611713860501504000000 beta2 26 12 4 [12, 4] = 0 := by
    have coef2p12p4p1 : classSum 304888344611713860501504000000 beta2 25 11 1 [12, 4, 1] = 0 := by
      decide +kernel
    have coef2p12p4p2 : classSum 304888344611713860501504000000 beta2 25 10 2 [12, 4, 2] = 0 := by
      decide +kernel
    have coef2p12p4p3 : classSum 304888344611713860501504000000 beta2 25 9 3 [12, 4, 3] = 0 := by
      have coef2p12p4p3p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [12, 4, 3, 1] = 0 := by
        decide +kernel
      have coef2p12p4p3p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [12, 4, 3, 2] = 0 := by
        decide +kernel
      have coef2p12p4p3p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [12, 4, 3, 3] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [12, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [12, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [12, 4, 3, 3]] : List ℤ).sum = 0
      refine (sumConsEq coef2p12p4p3p1 (sumConsEq coef2p12p4p3p2 (sumConsEq coef2p12p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p12p4p4 : classSum 304888344611713860501504000000 beta2 25 8 4 [12, 4, 4] = 0 := by
      have coef2p12p4p4p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [12, 4, 4, 1] = 0 := by
        decide +kernel
      have coef2p12p4p4p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [12, 4, 4, 2] = 0 := by
        decide +kernel
      have coef2p12p4p4p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [12, 4, 4, 3] = 0 := by
        decide +kernel
      have coef2p12p4p4p4 : classSum 304888344611713860501504000000 beta2 24 4 4 [12, 4, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [12, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [12, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [12, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 4 4 [12, 4, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p12p4p4p1 (sumConsEq coef2p12p4p4p2 (sumConsEq coef2p12p4p4p3 (sumConsEq coef2p12p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 11 1 [12, 4, 1], classSum 304888344611713860501504000000 beta2 25 10 2 [12, 4, 2], classSum 304888344611713860501504000000 beta2 25 9 3 [12, 4, 3], classSum 304888344611713860501504000000 beta2 25 8 4 [12, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef2p12p4p1 (sumConsEq coef2p12p4p2 (sumConsEq coef2p12p4p3 (sumConsEq coef2p12p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p12p5 : classSum 304888344611713860501504000000 beta2 26 11 5 [12, 5] = 0 := by
    have coef2p12p5p1 : classSum 304888344611713860501504000000 beta2 25 10 1 [12, 5, 1] = 0 := by
      decide +kernel
    have coef2p12p5p2 : classSum 304888344611713860501504000000 beta2 25 9 2 [12, 5, 2] = 0 := by
      decide +kernel
    have coef2p12p5p3 : classSum 304888344611713860501504000000 beta2 25 8 3 [12, 5, 3] = 0 := by
      have coef2p12p5p3p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [12, 5, 3, 1] = 0 := by
        decide +kernel
      have coef2p12p5p3p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [12, 5, 3, 2] = 0 := by
        decide +kernel
      have coef2p12p5p3p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [12, 5, 3, 3] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [12, 5, 3, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [12, 5, 3, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [12, 5, 3, 3]] : List ℤ).sum = 0
      refine (sumConsEq coef2p12p5p3p1 (sumConsEq coef2p12p5p3p2 (sumConsEq coef2p12p5p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p12p5p4 : classSum 304888344611713860501504000000 beta2 25 7 4 [12, 5, 4] = 0 := by
      have coef2p12p5p4p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [12, 5, 4, 1] = 0 := by
        decide +kernel
      have coef2p12p5p4p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [12, 5, 4, 2] = 0 := by
        decide +kernel
      have coef2p12p5p4p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [12, 5, 4, 3] = 0 := by
        decide +kernel
      have coef2p12p5p4p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [12, 5, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [12, 5, 4, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [12, 5, 4, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [12, 5, 4, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [12, 5, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p12p5p4p1 (sumConsEq coef2p12p5p4p2 (sumConsEq coef2p12p5p4p3 (sumConsEq coef2p12p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p12p5p5 : classSum 304888344611713860501504000000 beta2 25 6 5 [12, 5, 5] = 0 := by
      have coef2p12p5p5p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [12, 5, 5, 1] = 0 := by
        decide +kernel
      have coef2p12p5p5p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [12, 5, 5, 2] = 0 := by
        decide +kernel
      have coef2p12p5p5p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [12, 5, 5, 3] = 0 := by
        decide +kernel
      have coef2p12p5p5p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [12, 5, 5, 4] = 0 := by
        decide +kernel
      have coef2p12p5p5p5 : classSum 304888344611713860501504000000 beta2 24 1 5 [12, 5, 5, 5] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [12, 5, 5, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [12, 5, 5, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [12, 5, 5, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [12, 5, 5, 4], classSum 304888344611713860501504000000 beta2 24 1 5 [12, 5, 5, 5]] : List ℤ).sum = 0
      refine (sumConsEq coef2p12p5p5p1 (sumConsEq coef2p12p5p5p2 (sumConsEq coef2p12p5p5p3 (sumConsEq coef2p12p5p5p4 (sumConsEq coef2p12p5p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 10 1 [12, 5, 1], classSum 304888344611713860501504000000 beta2 25 9 2 [12, 5, 2], classSum 304888344611713860501504000000 beta2 25 8 3 [12, 5, 3], classSum 304888344611713860501504000000 beta2 25 7 4 [12, 5, 4], classSum 304888344611713860501504000000 beta2 25 6 5 [12, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef2p12p5p1 (sumConsEq coef2p12p5p2 (sumConsEq coef2p12p5p3 (sumConsEq coef2p12p5p4 (sumConsEq coef2p12p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p12p6 : classSum 304888344611713860501504000000 beta2 26 10 6 [12, 6] = 0 := by
    have coef2p12p6p1 : classSum 304888344611713860501504000000 beta2 25 9 1 [12, 6, 1] = 0 := by
      decide +kernel
    have coef2p12p6p2 : classSum 304888344611713860501504000000 beta2 25 8 2 [12, 6, 2] = 0 := by
      decide +kernel
    have coef2p12p6p3 : classSum 304888344611713860501504000000 beta2 25 7 3 [12, 6, 3] = 0 := by
      decide +kernel
    have coef2p12p6p4 : classSum 304888344611713860501504000000 beta2 25 6 4 [12, 6, 4] = 0 := by
      have coef2p12p6p4p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [12, 6, 4, 1] = 0 := by
        decide +kernel
      have coef2p12p6p4p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [12, 6, 4, 2] = 0 := by
        decide +kernel
      have coef2p12p6p4p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [12, 6, 4, 3] = 0 := by
        decide +kernel
      have coef2p12p6p4p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [12, 6, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [12, 6, 4, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [12, 6, 4, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [12, 6, 4, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [12, 6, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p12p6p4p1 (sumConsEq coef2p12p6p4p2 (sumConsEq coef2p12p6p4p3 (sumConsEq coef2p12p6p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p12p6p5 : classSum 304888344611713860501504000000 beta2 25 5 5 [12, 6, 5] = 0 := by
      decide +kernel
    have coef2p12p6p6 : classSum 304888344611713860501504000000 beta2 25 4 6 [12, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 9 1 [12, 6, 1], classSum 304888344611713860501504000000 beta2 25 8 2 [12, 6, 2], classSum 304888344611713860501504000000 beta2 25 7 3 [12, 6, 3], classSum 304888344611713860501504000000 beta2 25 6 4 [12, 6, 4], classSum 304888344611713860501504000000 beta2 25 5 5 [12, 6, 5], classSum 304888344611713860501504000000 beta2 25 4 6 [12, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p12p6p1 (sumConsEq coef2p12p6p2 (sumConsEq coef2p12p6p3 (sumConsEq coef2p12p6p4 (sumConsEq coef2p12p6p5 (sumConsEq coef2p12p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p12p7 : classSum 304888344611713860501504000000 beta2 26 9 7 [12, 7] = 0 := by
    have coef2p12p7p1 : classSum 304888344611713860501504000000 beta2 25 8 1 [12, 7, 1] = 0 := by
      decide +kernel
    have coef2p12p7p2 : classSum 304888344611713860501504000000 beta2 25 7 2 [12, 7, 2] = 0 := by
      decide +kernel
    have coef2p12p7p3 : classSum 304888344611713860501504000000 beta2 25 6 3 [12, 7, 3] = 0 := by
      decide +kernel
    have coef2p12p7p4 : classSum 304888344611713860501504000000 beta2 25 5 4 [12, 7, 4] = 0 := by
      decide +kernel
    have coef2p12p7p5 : classSum 304888344611713860501504000000 beta2 25 4 5 [12, 7, 5] = 0 := by
      decide +kernel
    have coef2p12p7p6 : classSum 304888344611713860501504000000 beta2 25 3 6 [12, 7, 6] = 0 := by
      decide +kernel
    have coef2p12p7p7 : classSum 304888344611713860501504000000 beta2 25 2 7 [12, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 8 1 [12, 7, 1], classSum 304888344611713860501504000000 beta2 25 7 2 [12, 7, 2], classSum 304888344611713860501504000000 beta2 25 6 3 [12, 7, 3], classSum 304888344611713860501504000000 beta2 25 5 4 [12, 7, 4], classSum 304888344611713860501504000000 beta2 25 4 5 [12, 7, 5], classSum 304888344611713860501504000000 beta2 25 3 6 [12, 7, 6], classSum 304888344611713860501504000000 beta2 25 2 7 [12, 7, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef2p12p7p1 (sumConsEq coef2p12p7p2 (sumConsEq coef2p12p7p3 (sumConsEq coef2p12p7p4 (sumConsEq coef2p12p7p5 (sumConsEq coef2p12p7p6 (sumConsEq coef2p12p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p12p8 : classSum 304888344611713860501504000000 beta2 26 8 8 [12, 8] = 0 := by
    have coef2p12p8p1 : classSum 304888344611713860501504000000 beta2 25 7 1 [12, 8, 1] = 0 := by
      decide +kernel
    have coef2p12p8p2 : classSum 304888344611713860501504000000 beta2 25 6 2 [12, 8, 2] = 0 := by
      decide +kernel
    have coef2p12p8p3 : classSum 304888344611713860501504000000 beta2 25 5 3 [12, 8, 3] = 0 := by
      decide +kernel
    have coef2p12p8p4 : classSum 304888344611713860501504000000 beta2 25 4 4 [12, 8, 4] = 0 := by
      decide +kernel
    have coef2p12p8p5 : classSum 304888344611713860501504000000 beta2 25 3 5 [12, 8, 5] = 0 := by
      decide +kernel
    have coef2p12p8p6 : classSum 304888344611713860501504000000 beta2 25 2 6 [12, 8, 6] = 0 := by
      decide +kernel
    have coef2p12p8p7 : classSum 304888344611713860501504000000 beta2 25 1 7 [12, 8, 7] = 0 := by
      decide +kernel
    have coef2p12p8p8 : classSum 304888344611713860501504000000 beta2 25 0 8 [12, 8, 8] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 7 1 [12, 8, 1], classSum 304888344611713860501504000000 beta2 25 6 2 [12, 8, 2], classSum 304888344611713860501504000000 beta2 25 5 3 [12, 8, 3], classSum 304888344611713860501504000000 beta2 25 4 4 [12, 8, 4], classSum 304888344611713860501504000000 beta2 25 3 5 [12, 8, 5], classSum 304888344611713860501504000000 beta2 25 2 6 [12, 8, 6], classSum 304888344611713860501504000000 beta2 25 1 7 [12, 8, 7], classSum 304888344611713860501504000000 beta2 25 0 8 [12, 8, 8]] : List ℤ).sum = 0
    refine (sumConsEq coef2p12p8p1 (sumConsEq coef2p12p8p2 (sumConsEq coef2p12p8p3 (sumConsEq coef2p12p8p4 (sumConsEq coef2p12p8p5 (sumConsEq coef2p12p8p6 (sumConsEq coef2p12p8p7 (sumConsEq coef2p12p8p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
    decide
  have coef2p12p9 : classSum 304888344611713860501504000000 beta2 26 7 9 [12, 9] = 0 := by
    have coef2p12p9p1 : classSum 304888344611713860501504000000 beta2 25 6 1 [12, 9, 1] = 0 := by
      decide +kernel
    have coef2p12p9p2 : classSum 304888344611713860501504000000 beta2 25 5 2 [12, 9, 2] = 0 := by
      decide +kernel
    have coef2p12p9p3 : classSum 304888344611713860501504000000 beta2 25 4 3 [12, 9, 3] = 0 := by
      decide +kernel
    have coef2p12p9p4 : classSum 304888344611713860501504000000 beta2 25 3 4 [12, 9, 4] = 0 := by
      decide +kernel
    have coef2p12p9p5 : classSum 304888344611713860501504000000 beta2 25 2 5 [12, 9, 5] = 0 := by
      decide +kernel
    have coef2p12p9p6 : classSum 304888344611713860501504000000 beta2 25 1 6 [12, 9, 6] = 0 := by
      decide +kernel
    have coef2p12p9p7 : classSum 304888344611713860501504000000 beta2 25 0 7 [12, 9, 7] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 6 1 [12, 9, 1], classSum 304888344611713860501504000000 beta2 25 5 2 [12, 9, 2], classSum 304888344611713860501504000000 beta2 25 4 3 [12, 9, 3], classSum 304888344611713860501504000000 beta2 25 3 4 [12, 9, 4], classSum 304888344611713860501504000000 beta2 25 2 5 [12, 9, 5], classSum 304888344611713860501504000000 beta2 25 1 6 [12, 9, 6], classSum 304888344611713860501504000000 beta2 25 0 7 [12, 9, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef2p12p9p1 (sumConsEq coef2p12p9p2 (sumConsEq coef2p12p9p3 (sumConsEq coef2p12p9p4 (sumConsEq coef2p12p9p5 (sumConsEq coef2p12p9p6 (sumConsEq coef2p12p9p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p12p10 : classSum 304888344611713860501504000000 beta2 26 6 10 [12, 10] = 0 := by
    have coef2p12p10p1 : classSum 304888344611713860501504000000 beta2 25 5 1 [12, 10, 1] = 0 := by
      decide +kernel
    have coef2p12p10p2 : classSum 304888344611713860501504000000 beta2 25 4 2 [12, 10, 2] = 0 := by
      decide +kernel
    have coef2p12p10p3 : classSum 304888344611713860501504000000 beta2 25 3 3 [12, 10, 3] = 0 := by
      decide +kernel
    have coef2p12p10p4 : classSum 304888344611713860501504000000 beta2 25 2 4 [12, 10, 4] = 0 := by
      decide +kernel
    have coef2p12p10p5 : classSum 304888344611713860501504000000 beta2 25 1 5 [12, 10, 5] = 0 := by
      decide +kernel
    have coef2p12p10p6 : classSum 304888344611713860501504000000 beta2 25 0 6 [12, 10, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 5 1 [12, 10, 1], classSum 304888344611713860501504000000 beta2 25 4 2 [12, 10, 2], classSum 304888344611713860501504000000 beta2 25 3 3 [12, 10, 3], classSum 304888344611713860501504000000 beta2 25 2 4 [12, 10, 4], classSum 304888344611713860501504000000 beta2 25 1 5 [12, 10, 5], classSum 304888344611713860501504000000 beta2 25 0 6 [12, 10, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p12p10p1 (sumConsEq coef2p12p10p2 (sumConsEq coef2p12p10p3 (sumConsEq coef2p12p10p4 (sumConsEq coef2p12p10p5 (sumConsEq coef2p12p10p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p12p11 : classSum 304888344611713860501504000000 beta2 26 5 11 [12, 11] = 0 := by
    decide +kernel
  have coef2p12p12 : classSum 304888344611713860501504000000 beta2 26 4 12 [12, 12] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 15 1 [12, 1], classSum 304888344611713860501504000000 beta2 26 14 2 [12, 2], classSum 304888344611713860501504000000 beta2 26 13 3 [12, 3], classSum 304888344611713860501504000000 beta2 26 12 4 [12, 4], classSum 304888344611713860501504000000 beta2 26 11 5 [12, 5], classSum 304888344611713860501504000000 beta2 26 10 6 [12, 6], classSum 304888344611713860501504000000 beta2 26 9 7 [12, 7], classSum 304888344611713860501504000000 beta2 26 8 8 [12, 8], classSum 304888344611713860501504000000 beta2 26 7 9 [12, 9], classSum 304888344611713860501504000000 beta2 26 6 10 [12, 10], classSum 304888344611713860501504000000 beta2 26 5 11 [12, 11], classSum 304888344611713860501504000000 beta2 26 4 12 [12, 12]] : List ℤ).sum = 0
  refine (sumConsEq coef2p12p1 (sumConsEq coef2p12p2 (sumConsEq coef2p12p3 (sumConsEq coef2p12p4 (sumConsEq coef2p12p5 (sumConsEq coef2p12p6 (sumConsEq coef2p12p7 (sumConsEq coef2p12p8 (sumConsEq coef2p12p9 (sumConsEq coef2p12p10 (sumConsEq coef2p12p11 (sumConsEq coef2p12p12 (show ([] : List ℤ).sum = [].sum from rfl))))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p13 :
    classSum 304888344611713860501504000000 beta2 27 15 13 [13] = 0 := by
  have coef2p13p1 : classSum 304888344611713860501504000000 beta2 26 14 1 [13, 1] = 0 := by
    decide +kernel
  have coef2p13p2 : classSum 304888344611713860501504000000 beta2 26 13 2 [13, 2] = 0 := by
    decide +kernel
  have coef2p13p3 : classSum 304888344611713860501504000000 beta2 26 12 3 [13, 3] = 0 := by
    have coef2p13p3p1 : classSum 304888344611713860501504000000 beta2 25 11 1 [13, 3, 1] = 0 := by
      decide +kernel
    have coef2p13p3p2 : classSum 304888344611713860501504000000 beta2 25 10 2 [13, 3, 2] = 0 := by
      decide +kernel
    have coef2p13p3p3 : classSum 304888344611713860501504000000 beta2 25 9 3 [13, 3, 3] = 0 := by
      have coef2p13p3p3p1 : classSum 304888344611713860501504000000 beta2 24 8 1 [13, 3, 3, 1] = 0 := by
        decide +kernel
      have coef2p13p3p3p2 : classSum 304888344611713860501504000000 beta2 24 7 2 [13, 3, 3, 2] = 0 := by
        decide +kernel
      have coef2p13p3p3p3 : classSum 304888344611713860501504000000 beta2 24 6 3 [13, 3, 3, 3] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 8 1 [13, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 7 2 [13, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 6 3 [13, 3, 3, 3]] : List ℤ).sum = 0
      refine (sumConsEq coef2p13p3p3p1 (sumConsEq coef2p13p3p3p2 (sumConsEq coef2p13p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 11 1 [13, 3, 1], classSum 304888344611713860501504000000 beta2 25 10 2 [13, 3, 2], classSum 304888344611713860501504000000 beta2 25 9 3 [13, 3, 3]] : List ℤ).sum = 0
    refine (sumConsEq coef2p13p3p1 (sumConsEq coef2p13p3p2 (sumConsEq coef2p13p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p13p4 : classSum 304888344611713860501504000000 beta2 26 11 4 [13, 4] = 0 := by
    have coef2p13p4p1 : classSum 304888344611713860501504000000 beta2 25 10 1 [13, 4, 1] = 0 := by
      decide +kernel
    have coef2p13p4p2 : classSum 304888344611713860501504000000 beta2 25 9 2 [13, 4, 2] = 0 := by
      decide +kernel
    have coef2p13p4p3 : classSum 304888344611713860501504000000 beta2 25 8 3 [13, 4, 3] = 0 := by
      have coef2p13p4p3p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [13, 4, 3, 1] = 0 := by
        decide +kernel
      have coef2p13p4p3p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [13, 4, 3, 2] = 0 := by
        decide +kernel
      have coef2p13p4p3p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [13, 4, 3, 3] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [13, 4, 3, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [13, 4, 3, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [13, 4, 3, 3]] : List ℤ).sum = 0
      refine (sumConsEq coef2p13p4p3p1 (sumConsEq coef2p13p4p3p2 (sumConsEq coef2p13p4p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    have coef2p13p4p4 : classSum 304888344611713860501504000000 beta2 25 7 4 [13, 4, 4] = 0 := by
      have coef2p13p4p4p1 : classSum 304888344611713860501504000000 beta2 24 6 1 [13, 4, 4, 1] = 0 := by
        decide +kernel
      have coef2p13p4p4p2 : classSum 304888344611713860501504000000 beta2 24 5 2 [13, 4, 4, 2] = 0 := by
        decide +kernel
      have coef2p13p4p4p3 : classSum 304888344611713860501504000000 beta2 24 4 3 [13, 4, 4, 3] = 0 := by
        decide +kernel
      have coef2p13p4p4p4 : classSum 304888344611713860501504000000 beta2 24 3 4 [13, 4, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 6 1 [13, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 5 2 [13, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 4 3 [13, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 3 4 [13, 4, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p13p4p4p1 (sumConsEq coef2p13p4p4p2 (sumConsEq coef2p13p4p4p3 (sumConsEq coef2p13p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 10 1 [13, 4, 1], classSum 304888344611713860501504000000 beta2 25 9 2 [13, 4, 2], classSum 304888344611713860501504000000 beta2 25 8 3 [13, 4, 3], classSum 304888344611713860501504000000 beta2 25 7 4 [13, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef2p13p4p1 (sumConsEq coef2p13p4p2 (sumConsEq coef2p13p4p3 (sumConsEq coef2p13p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p13p5 : classSum 304888344611713860501504000000 beta2 26 10 5 [13, 5] = 0 := by
    have coef2p13p5p1 : classSum 304888344611713860501504000000 beta2 25 9 1 [13, 5, 1] = 0 := by
      decide +kernel
    have coef2p13p5p2 : classSum 304888344611713860501504000000 beta2 25 8 2 [13, 5, 2] = 0 := by
      decide +kernel
    have coef2p13p5p3 : classSum 304888344611713860501504000000 beta2 25 7 3 [13, 5, 3] = 0 := by
      decide +kernel
    have coef2p13p5p4 : classSum 304888344611713860501504000000 beta2 25 6 4 [13, 5, 4] = 0 := by
      have coef2p13p5p4p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [13, 5, 4, 1] = 0 := by
        decide +kernel
      have coef2p13p5p4p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [13, 5, 4, 2] = 0 := by
        decide +kernel
      have coef2p13p5p4p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [13, 5, 4, 3] = 0 := by
        decide +kernel
      have coef2p13p5p4p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [13, 5, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [13, 5, 4, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [13, 5, 4, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [13, 5, 4, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [13, 5, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p13p5p4p1 (sumConsEq coef2p13p5p4p2 (sumConsEq coef2p13p5p4p3 (sumConsEq coef2p13p5p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    have coef2p13p5p5 : classSum 304888344611713860501504000000 beta2 25 5 5 [13, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 9 1 [13, 5, 1], classSum 304888344611713860501504000000 beta2 25 8 2 [13, 5, 2], classSum 304888344611713860501504000000 beta2 25 7 3 [13, 5, 3], classSum 304888344611713860501504000000 beta2 25 6 4 [13, 5, 4], classSum 304888344611713860501504000000 beta2 25 5 5 [13, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef2p13p5p1 (sumConsEq coef2p13p5p2 (sumConsEq coef2p13p5p3 (sumConsEq coef2p13p5p4 (sumConsEq coef2p13p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p13p6 : classSum 304888344611713860501504000000 beta2 26 9 6 [13, 6] = 0 := by
    have coef2p13p6p1 : classSum 304888344611713860501504000000 beta2 25 8 1 [13, 6, 1] = 0 := by
      decide +kernel
    have coef2p13p6p2 : classSum 304888344611713860501504000000 beta2 25 7 2 [13, 6, 2] = 0 := by
      decide +kernel
    have coef2p13p6p3 : classSum 304888344611713860501504000000 beta2 25 6 3 [13, 6, 3] = 0 := by
      decide +kernel
    have coef2p13p6p4 : classSum 304888344611713860501504000000 beta2 25 5 4 [13, 6, 4] = 0 := by
      decide +kernel
    have coef2p13p6p5 : classSum 304888344611713860501504000000 beta2 25 4 5 [13, 6, 5] = 0 := by
      decide +kernel
    have coef2p13p6p6 : classSum 304888344611713860501504000000 beta2 25 3 6 [13, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 8 1 [13, 6, 1], classSum 304888344611713860501504000000 beta2 25 7 2 [13, 6, 2], classSum 304888344611713860501504000000 beta2 25 6 3 [13, 6, 3], classSum 304888344611713860501504000000 beta2 25 5 4 [13, 6, 4], classSum 304888344611713860501504000000 beta2 25 4 5 [13, 6, 5], classSum 304888344611713860501504000000 beta2 25 3 6 [13, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p13p6p1 (sumConsEq coef2p13p6p2 (sumConsEq coef2p13p6p3 (sumConsEq coef2p13p6p4 (sumConsEq coef2p13p6p5 (sumConsEq coef2p13p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p13p7 : classSum 304888344611713860501504000000 beta2 26 8 7 [13, 7] = 0 := by
    have coef2p13p7p1 : classSum 304888344611713860501504000000 beta2 25 7 1 [13, 7, 1] = 0 := by
      decide +kernel
    have coef2p13p7p2 : classSum 304888344611713860501504000000 beta2 25 6 2 [13, 7, 2] = 0 := by
      decide +kernel
    have coef2p13p7p3 : classSum 304888344611713860501504000000 beta2 25 5 3 [13, 7, 3] = 0 := by
      decide +kernel
    have coef2p13p7p4 : classSum 304888344611713860501504000000 beta2 25 4 4 [13, 7, 4] = 0 := by
      decide +kernel
    have coef2p13p7p5 : classSum 304888344611713860501504000000 beta2 25 3 5 [13, 7, 5] = 0 := by
      decide +kernel
    have coef2p13p7p6 : classSum 304888344611713860501504000000 beta2 25 2 6 [13, 7, 6] = 0 := by
      decide +kernel
    have coef2p13p7p7 : classSum 304888344611713860501504000000 beta2 25 1 7 [13, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 7 1 [13, 7, 1], classSum 304888344611713860501504000000 beta2 25 6 2 [13, 7, 2], classSum 304888344611713860501504000000 beta2 25 5 3 [13, 7, 3], classSum 304888344611713860501504000000 beta2 25 4 4 [13, 7, 4], classSum 304888344611713860501504000000 beta2 25 3 5 [13, 7, 5], classSum 304888344611713860501504000000 beta2 25 2 6 [13, 7, 6], classSum 304888344611713860501504000000 beta2 25 1 7 [13, 7, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef2p13p7p1 (sumConsEq coef2p13p7p2 (sumConsEq coef2p13p7p3 (sumConsEq coef2p13p7p4 (sumConsEq coef2p13p7p5 (sumConsEq coef2p13p7p6 (sumConsEq coef2p13p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p13p8 : classSum 304888344611713860501504000000 beta2 26 7 8 [13, 8] = 0 := by
    have coef2p13p8p1 : classSum 304888344611713860501504000000 beta2 25 6 1 [13, 8, 1] = 0 := by
      decide +kernel
    have coef2p13p8p2 : classSum 304888344611713860501504000000 beta2 25 5 2 [13, 8, 2] = 0 := by
      decide +kernel
    have coef2p13p8p3 : classSum 304888344611713860501504000000 beta2 25 4 3 [13, 8, 3] = 0 := by
      decide +kernel
    have coef2p13p8p4 : classSum 304888344611713860501504000000 beta2 25 3 4 [13, 8, 4] = 0 := by
      decide +kernel
    have coef2p13p8p5 : classSum 304888344611713860501504000000 beta2 25 2 5 [13, 8, 5] = 0 := by
      decide +kernel
    have coef2p13p8p6 : classSum 304888344611713860501504000000 beta2 25 1 6 [13, 8, 6] = 0 := by
      decide +kernel
    have coef2p13p8p7 : classSum 304888344611713860501504000000 beta2 25 0 7 [13, 8, 7] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 6 1 [13, 8, 1], classSum 304888344611713860501504000000 beta2 25 5 2 [13, 8, 2], classSum 304888344611713860501504000000 beta2 25 4 3 [13, 8, 3], classSum 304888344611713860501504000000 beta2 25 3 4 [13, 8, 4], classSum 304888344611713860501504000000 beta2 25 2 5 [13, 8, 5], classSum 304888344611713860501504000000 beta2 25 1 6 [13, 8, 6], classSum 304888344611713860501504000000 beta2 25 0 7 [13, 8, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef2p13p8p1 (sumConsEq coef2p13p8p2 (sumConsEq coef2p13p8p3 (sumConsEq coef2p13p8p4 (sumConsEq coef2p13p8p5 (sumConsEq coef2p13p8p6 (sumConsEq coef2p13p8p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p13p9 : classSum 304888344611713860501504000000 beta2 26 6 9 [13, 9] = 0 := by
    have coef2p13p9p1 : classSum 304888344611713860501504000000 beta2 25 5 1 [13, 9, 1] = 0 := by
      decide +kernel
    have coef2p13p9p2 : classSum 304888344611713860501504000000 beta2 25 4 2 [13, 9, 2] = 0 := by
      decide +kernel
    have coef2p13p9p3 : classSum 304888344611713860501504000000 beta2 25 3 3 [13, 9, 3] = 0 := by
      decide +kernel
    have coef2p13p9p4 : classSum 304888344611713860501504000000 beta2 25 2 4 [13, 9, 4] = 0 := by
      decide +kernel
    have coef2p13p9p5 : classSum 304888344611713860501504000000 beta2 25 1 5 [13, 9, 5] = 0 := by
      decide +kernel
    have coef2p13p9p6 : classSum 304888344611713860501504000000 beta2 25 0 6 [13, 9, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 5 1 [13, 9, 1], classSum 304888344611713860501504000000 beta2 25 4 2 [13, 9, 2], classSum 304888344611713860501504000000 beta2 25 3 3 [13, 9, 3], classSum 304888344611713860501504000000 beta2 25 2 4 [13, 9, 4], classSum 304888344611713860501504000000 beta2 25 1 5 [13, 9, 5], classSum 304888344611713860501504000000 beta2 25 0 6 [13, 9, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p13p9p1 (sumConsEq coef2p13p9p2 (sumConsEq coef2p13p9p3 (sumConsEq coef2p13p9p4 (sumConsEq coef2p13p9p5 (sumConsEq coef2p13p9p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p13p10 : classSum 304888344611713860501504000000 beta2 26 5 10 [13, 10] = 0 := by
    decide +kernel
  have coef2p13p11 : classSum 304888344611713860501504000000 beta2 26 4 11 [13, 11] = 0 := by
    decide +kernel
  have coef2p13p12 : classSum 304888344611713860501504000000 beta2 26 3 12 [13, 12] = 0 := by
    decide +kernel
  have coef2p13p13 : classSum 304888344611713860501504000000 beta2 26 2 13 [13, 13] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 14 1 [13, 1], classSum 304888344611713860501504000000 beta2 26 13 2 [13, 2], classSum 304888344611713860501504000000 beta2 26 12 3 [13, 3], classSum 304888344611713860501504000000 beta2 26 11 4 [13, 4], classSum 304888344611713860501504000000 beta2 26 10 5 [13, 5], classSum 304888344611713860501504000000 beta2 26 9 6 [13, 6], classSum 304888344611713860501504000000 beta2 26 8 7 [13, 7], classSum 304888344611713860501504000000 beta2 26 7 8 [13, 8], classSum 304888344611713860501504000000 beta2 26 6 9 [13, 9], classSum 304888344611713860501504000000 beta2 26 5 10 [13, 10], classSum 304888344611713860501504000000 beta2 26 4 11 [13, 11], classSum 304888344611713860501504000000 beta2 26 3 12 [13, 12], classSum 304888344611713860501504000000 beta2 26 2 13 [13, 13]] : List ℤ).sum = 0
  refine (sumConsEq coef2p13p1 (sumConsEq coef2p13p2 (sumConsEq coef2p13p3 (sumConsEq coef2p13p4 (sumConsEq coef2p13p5 (sumConsEq coef2p13p6 (sumConsEq coef2p13p7 (sumConsEq coef2p13p8 (sumConsEq coef2p13p9 (sumConsEq coef2p13p10 (sumConsEq coef2p13p11 (sumConsEq coef2p13p12 (sumConsEq coef2p13p13 (show ([] : List ℤ).sum = [].sum from rfl)))))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p14 :
    classSum 304888344611713860501504000000 beta2 27 14 14 [14] = 0 := by
  have coef2p14p1 : classSum 304888344611713860501504000000 beta2 26 13 1 [14, 1] = 0 := by
    decide +kernel
  have coef2p14p2 : classSum 304888344611713860501504000000 beta2 26 12 2 [14, 2] = 0 := by
    decide +kernel
  have coef2p14p3 : classSum 304888344611713860501504000000 beta2 26 11 3 [14, 3] = 0 := by
    have coef2p14p3p1 : classSum 304888344611713860501504000000 beta2 25 10 1 [14, 3, 1] = 0 := by
      decide +kernel
    have coef2p14p3p2 : classSum 304888344611713860501504000000 beta2 25 9 2 [14, 3, 2] = 0 := by
      decide +kernel
    have coef2p14p3p3 : classSum 304888344611713860501504000000 beta2 25 8 3 [14, 3, 3] = 0 := by
      have coef2p14p3p3p1 : classSum 304888344611713860501504000000 beta2 24 7 1 [14, 3, 3, 1] = 0 := by
        decide +kernel
      have coef2p14p3p3p2 : classSum 304888344611713860501504000000 beta2 24 6 2 [14, 3, 3, 2] = 0 := by
        decide +kernel
      have coef2p14p3p3p3 : classSum 304888344611713860501504000000 beta2 24 5 3 [14, 3, 3, 3] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 7 1 [14, 3, 3, 1], classSum 304888344611713860501504000000 beta2 24 6 2 [14, 3, 3, 2], classSum 304888344611713860501504000000 beta2 24 5 3 [14, 3, 3, 3]] : List ℤ).sum = 0
      refine (sumConsEq coef2p14p3p3p1 (sumConsEq coef2p14p3p3p2 (sumConsEq coef2p14p3p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 10 1 [14, 3, 1], classSum 304888344611713860501504000000 beta2 25 9 2 [14, 3, 2], classSum 304888344611713860501504000000 beta2 25 8 3 [14, 3, 3]] : List ℤ).sum = 0
    refine (sumConsEq coef2p14p3p1 (sumConsEq coef2p14p3p2 (sumConsEq coef2p14p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p14p4 : classSum 304888344611713860501504000000 beta2 26 10 4 [14, 4] = 0 := by
    have coef2p14p4p1 : classSum 304888344611713860501504000000 beta2 25 9 1 [14, 4, 1] = 0 := by
      decide +kernel
    have coef2p14p4p2 : classSum 304888344611713860501504000000 beta2 25 8 2 [14, 4, 2] = 0 := by
      decide +kernel
    have coef2p14p4p3 : classSum 304888344611713860501504000000 beta2 25 7 3 [14, 4, 3] = 0 := by
      decide +kernel
    have coef2p14p4p4 : classSum 304888344611713860501504000000 beta2 25 6 4 [14, 4, 4] = 0 := by
      have coef2p14p4p4p1 : classSum 304888344611713860501504000000 beta2 24 5 1 [14, 4, 4, 1] = 0 := by
        decide +kernel
      have coef2p14p4p4p2 : classSum 304888344611713860501504000000 beta2 24 4 2 [14, 4, 4, 2] = 0 := by
        decide +kernel
      have coef2p14p4p4p3 : classSum 304888344611713860501504000000 beta2 24 3 3 [14, 4, 4, 3] = 0 := by
        decide +kernel
      have coef2p14p4p4p4 : classSum 304888344611713860501504000000 beta2 24 2 4 [14, 4, 4, 4] = 0 := by
        decide +kernel
      change ([classSum 304888344611713860501504000000 beta2 24 5 1 [14, 4, 4, 1], classSum 304888344611713860501504000000 beta2 24 4 2 [14, 4, 4, 2], classSum 304888344611713860501504000000 beta2 24 3 3 [14, 4, 4, 3], classSum 304888344611713860501504000000 beta2 24 2 4 [14, 4, 4, 4]] : List ℤ).sum = 0
      refine (sumConsEq coef2p14p4p4p1 (sumConsEq coef2p14p4p4p2 (sumConsEq coef2p14p4p4p3 (sumConsEq coef2p14p4p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
      decide
    change ([classSum 304888344611713860501504000000 beta2 25 9 1 [14, 4, 1], classSum 304888344611713860501504000000 beta2 25 8 2 [14, 4, 2], classSum 304888344611713860501504000000 beta2 25 7 3 [14, 4, 3], classSum 304888344611713860501504000000 beta2 25 6 4 [14, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef2p14p4p1 (sumConsEq coef2p14p4p2 (sumConsEq coef2p14p4p3 (sumConsEq coef2p14p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p14p5 : classSum 304888344611713860501504000000 beta2 26 9 5 [14, 5] = 0 := by
    have coef2p14p5p1 : classSum 304888344611713860501504000000 beta2 25 8 1 [14, 5, 1] = 0 := by
      decide +kernel
    have coef2p14p5p2 : classSum 304888344611713860501504000000 beta2 25 7 2 [14, 5, 2] = 0 := by
      decide +kernel
    have coef2p14p5p3 : classSum 304888344611713860501504000000 beta2 25 6 3 [14, 5, 3] = 0 := by
      decide +kernel
    have coef2p14p5p4 : classSum 304888344611713860501504000000 beta2 25 5 4 [14, 5, 4] = 0 := by
      decide +kernel
    have coef2p14p5p5 : classSum 304888344611713860501504000000 beta2 25 4 5 [14, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 8 1 [14, 5, 1], classSum 304888344611713860501504000000 beta2 25 7 2 [14, 5, 2], classSum 304888344611713860501504000000 beta2 25 6 3 [14, 5, 3], classSum 304888344611713860501504000000 beta2 25 5 4 [14, 5, 4], classSum 304888344611713860501504000000 beta2 25 4 5 [14, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef2p14p5p1 (sumConsEq coef2p14p5p2 (sumConsEq coef2p14p5p3 (sumConsEq coef2p14p5p4 (sumConsEq coef2p14p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p14p6 : classSum 304888344611713860501504000000 beta2 26 8 6 [14, 6] = 0 := by
    have coef2p14p6p1 : classSum 304888344611713860501504000000 beta2 25 7 1 [14, 6, 1] = 0 := by
      decide +kernel
    have coef2p14p6p2 : classSum 304888344611713860501504000000 beta2 25 6 2 [14, 6, 2] = 0 := by
      decide +kernel
    have coef2p14p6p3 : classSum 304888344611713860501504000000 beta2 25 5 3 [14, 6, 3] = 0 := by
      decide +kernel
    have coef2p14p6p4 : classSum 304888344611713860501504000000 beta2 25 4 4 [14, 6, 4] = 0 := by
      decide +kernel
    have coef2p14p6p5 : classSum 304888344611713860501504000000 beta2 25 3 5 [14, 6, 5] = 0 := by
      decide +kernel
    have coef2p14p6p6 : classSum 304888344611713860501504000000 beta2 25 2 6 [14, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 7 1 [14, 6, 1], classSum 304888344611713860501504000000 beta2 25 6 2 [14, 6, 2], classSum 304888344611713860501504000000 beta2 25 5 3 [14, 6, 3], classSum 304888344611713860501504000000 beta2 25 4 4 [14, 6, 4], classSum 304888344611713860501504000000 beta2 25 3 5 [14, 6, 5], classSum 304888344611713860501504000000 beta2 25 2 6 [14, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p14p6p1 (sumConsEq coef2p14p6p2 (sumConsEq coef2p14p6p3 (sumConsEq coef2p14p6p4 (sumConsEq coef2p14p6p5 (sumConsEq coef2p14p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p14p7 : classSum 304888344611713860501504000000 beta2 26 7 7 [14, 7] = 0 := by
    have coef2p14p7p1 : classSum 304888344611713860501504000000 beta2 25 6 1 [14, 7, 1] = 0 := by
      decide +kernel
    have coef2p14p7p2 : classSum 304888344611713860501504000000 beta2 25 5 2 [14, 7, 2] = 0 := by
      decide +kernel
    have coef2p14p7p3 : classSum 304888344611713860501504000000 beta2 25 4 3 [14, 7, 3] = 0 := by
      decide +kernel
    have coef2p14p7p4 : classSum 304888344611713860501504000000 beta2 25 3 4 [14, 7, 4] = 0 := by
      decide +kernel
    have coef2p14p7p5 : classSum 304888344611713860501504000000 beta2 25 2 5 [14, 7, 5] = 0 := by
      decide +kernel
    have coef2p14p7p6 : classSum 304888344611713860501504000000 beta2 25 1 6 [14, 7, 6] = 0 := by
      decide +kernel
    have coef2p14p7p7 : classSum 304888344611713860501504000000 beta2 25 0 7 [14, 7, 7] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 6 1 [14, 7, 1], classSum 304888344611713860501504000000 beta2 25 5 2 [14, 7, 2], classSum 304888344611713860501504000000 beta2 25 4 3 [14, 7, 3], classSum 304888344611713860501504000000 beta2 25 3 4 [14, 7, 4], classSum 304888344611713860501504000000 beta2 25 2 5 [14, 7, 5], classSum 304888344611713860501504000000 beta2 25 1 6 [14, 7, 6], classSum 304888344611713860501504000000 beta2 25 0 7 [14, 7, 7]] : List ℤ).sum = 0
    refine (sumConsEq coef2p14p7p1 (sumConsEq coef2p14p7p2 (sumConsEq coef2p14p7p3 (sumConsEq coef2p14p7p4 (sumConsEq coef2p14p7p5 (sumConsEq coef2p14p7p6 (sumConsEq coef2p14p7p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
    decide
  have coef2p14p8 : classSum 304888344611713860501504000000 beta2 26 6 8 [14, 8] = 0 := by
    have coef2p14p8p1 : classSum 304888344611713860501504000000 beta2 25 5 1 [14, 8, 1] = 0 := by
      decide +kernel
    have coef2p14p8p2 : classSum 304888344611713860501504000000 beta2 25 4 2 [14, 8, 2] = 0 := by
      decide +kernel
    have coef2p14p8p3 : classSum 304888344611713860501504000000 beta2 25 3 3 [14, 8, 3] = 0 := by
      decide +kernel
    have coef2p14p8p4 : classSum 304888344611713860501504000000 beta2 25 2 4 [14, 8, 4] = 0 := by
      decide +kernel
    have coef2p14p8p5 : classSum 304888344611713860501504000000 beta2 25 1 5 [14, 8, 5] = 0 := by
      decide +kernel
    have coef2p14p8p6 : classSum 304888344611713860501504000000 beta2 25 0 6 [14, 8, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 5 1 [14, 8, 1], classSum 304888344611713860501504000000 beta2 25 4 2 [14, 8, 2], classSum 304888344611713860501504000000 beta2 25 3 3 [14, 8, 3], classSum 304888344611713860501504000000 beta2 25 2 4 [14, 8, 4], classSum 304888344611713860501504000000 beta2 25 1 5 [14, 8, 5], classSum 304888344611713860501504000000 beta2 25 0 6 [14, 8, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p14p8p1 (sumConsEq coef2p14p8p2 (sumConsEq coef2p14p8p3 (sumConsEq coef2p14p8p4 (sumConsEq coef2p14p8p5 (sumConsEq coef2p14p8p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p14p9 : classSum 304888344611713860501504000000 beta2 26 5 9 [14, 9] = 0 := by
    decide +kernel
  have coef2p14p10 : classSum 304888344611713860501504000000 beta2 26 4 10 [14, 10] = 0 := by
    decide +kernel
  have coef2p14p11 : classSum 304888344611713860501504000000 beta2 26 3 11 [14, 11] = 0 := by
    decide +kernel
  have coef2p14p12 : classSum 304888344611713860501504000000 beta2 26 2 12 [14, 12] = 0 := by
    decide +kernel
  have coef2p14p13 : classSum 304888344611713860501504000000 beta2 26 1 13 [14, 13] = 0 := by
    decide +kernel
  have coef2p14p14 : classSum 304888344611713860501504000000 beta2 26 0 14 [14, 14] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 13 1 [14, 1], classSum 304888344611713860501504000000 beta2 26 12 2 [14, 2], classSum 304888344611713860501504000000 beta2 26 11 3 [14, 3], classSum 304888344611713860501504000000 beta2 26 10 4 [14, 4], classSum 304888344611713860501504000000 beta2 26 9 5 [14, 5], classSum 304888344611713860501504000000 beta2 26 8 6 [14, 6], classSum 304888344611713860501504000000 beta2 26 7 7 [14, 7], classSum 304888344611713860501504000000 beta2 26 6 8 [14, 8], classSum 304888344611713860501504000000 beta2 26 5 9 [14, 9], classSum 304888344611713860501504000000 beta2 26 4 10 [14, 10], classSum 304888344611713860501504000000 beta2 26 3 11 [14, 11], classSum 304888344611713860501504000000 beta2 26 2 12 [14, 12], classSum 304888344611713860501504000000 beta2 26 1 13 [14, 13], classSum 304888344611713860501504000000 beta2 26 0 14 [14, 14]] : List ℤ).sum = 0
  refine (sumConsEq coef2p14p1 (sumConsEq coef2p14p2 (sumConsEq coef2p14p3 (sumConsEq coef2p14p4 (sumConsEq coef2p14p5 (sumConsEq coef2p14p6 (sumConsEq coef2p14p7 (sumConsEq coef2p14p8 (sumConsEq coef2p14p9 (sumConsEq coef2p14p10 (sumConsEq coef2p14p11 (sumConsEq coef2p14p12 (sumConsEq coef2p14p13 (sumConsEq coef2p14p14 (show ([] : List ℤ).sum = [].sum from rfl))))))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p15 :
    classSum 304888344611713860501504000000 beta2 27 13 15 [15] = 0 := by
  have coef2p15p1 : classSum 304888344611713860501504000000 beta2 26 12 1 [15, 1] = 0 := by
    decide +kernel
  have coef2p15p2 : classSum 304888344611713860501504000000 beta2 26 11 2 [15, 2] = 0 := by
    decide +kernel
  have coef2p15p3 : classSum 304888344611713860501504000000 beta2 26 10 3 [15, 3] = 0 := by
    have coef2p15p3p1 : classSum 304888344611713860501504000000 beta2 25 9 1 [15, 3, 1] = 0 := by
      decide +kernel
    have coef2p15p3p2 : classSum 304888344611713860501504000000 beta2 25 8 2 [15, 3, 2] = 0 := by
      decide +kernel
    have coef2p15p3p3 : classSum 304888344611713860501504000000 beta2 25 7 3 [15, 3, 3] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 9 1 [15, 3, 1], classSum 304888344611713860501504000000 beta2 25 8 2 [15, 3, 2], classSum 304888344611713860501504000000 beta2 25 7 3 [15, 3, 3]] : List ℤ).sum = 0
    refine (sumConsEq coef2p15p3p1 (sumConsEq coef2p15p3p2 (sumConsEq coef2p15p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p15p4 : classSum 304888344611713860501504000000 beta2 26 9 4 [15, 4] = 0 := by
    have coef2p15p4p1 : classSum 304888344611713860501504000000 beta2 25 8 1 [15, 4, 1] = 0 := by
      decide +kernel
    have coef2p15p4p2 : classSum 304888344611713860501504000000 beta2 25 7 2 [15, 4, 2] = 0 := by
      decide +kernel
    have coef2p15p4p3 : classSum 304888344611713860501504000000 beta2 25 6 3 [15, 4, 3] = 0 := by
      decide +kernel
    have coef2p15p4p4 : classSum 304888344611713860501504000000 beta2 25 5 4 [15, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 8 1 [15, 4, 1], classSum 304888344611713860501504000000 beta2 25 7 2 [15, 4, 2], classSum 304888344611713860501504000000 beta2 25 6 3 [15, 4, 3], classSum 304888344611713860501504000000 beta2 25 5 4 [15, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef2p15p4p1 (sumConsEq coef2p15p4p2 (sumConsEq coef2p15p4p3 (sumConsEq coef2p15p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p15p5 : classSum 304888344611713860501504000000 beta2 26 8 5 [15, 5] = 0 := by
    have coef2p15p5p1 : classSum 304888344611713860501504000000 beta2 25 7 1 [15, 5, 1] = 0 := by
      decide +kernel
    have coef2p15p5p2 : classSum 304888344611713860501504000000 beta2 25 6 2 [15, 5, 2] = 0 := by
      decide +kernel
    have coef2p15p5p3 : classSum 304888344611713860501504000000 beta2 25 5 3 [15, 5, 3] = 0 := by
      decide +kernel
    have coef2p15p5p4 : classSum 304888344611713860501504000000 beta2 25 4 4 [15, 5, 4] = 0 := by
      decide +kernel
    have coef2p15p5p5 : classSum 304888344611713860501504000000 beta2 25 3 5 [15, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 7 1 [15, 5, 1], classSum 304888344611713860501504000000 beta2 25 6 2 [15, 5, 2], classSum 304888344611713860501504000000 beta2 25 5 3 [15, 5, 3], classSum 304888344611713860501504000000 beta2 25 4 4 [15, 5, 4], classSum 304888344611713860501504000000 beta2 25 3 5 [15, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef2p15p5p1 (sumConsEq coef2p15p5p2 (sumConsEq coef2p15p5p3 (sumConsEq coef2p15p5p4 (sumConsEq coef2p15p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p15p6 : classSum 304888344611713860501504000000 beta2 26 7 6 [15, 6] = 0 := by
    have coef2p15p6p1 : classSum 304888344611713860501504000000 beta2 25 6 1 [15, 6, 1] = 0 := by
      decide +kernel
    have coef2p15p6p2 : classSum 304888344611713860501504000000 beta2 25 5 2 [15, 6, 2] = 0 := by
      decide +kernel
    have coef2p15p6p3 : classSum 304888344611713860501504000000 beta2 25 4 3 [15, 6, 3] = 0 := by
      decide +kernel
    have coef2p15p6p4 : classSum 304888344611713860501504000000 beta2 25 3 4 [15, 6, 4] = 0 := by
      decide +kernel
    have coef2p15p6p5 : classSum 304888344611713860501504000000 beta2 25 2 5 [15, 6, 5] = 0 := by
      decide +kernel
    have coef2p15p6p6 : classSum 304888344611713860501504000000 beta2 25 1 6 [15, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 6 1 [15, 6, 1], classSum 304888344611713860501504000000 beta2 25 5 2 [15, 6, 2], classSum 304888344611713860501504000000 beta2 25 4 3 [15, 6, 3], classSum 304888344611713860501504000000 beta2 25 3 4 [15, 6, 4], classSum 304888344611713860501504000000 beta2 25 2 5 [15, 6, 5], classSum 304888344611713860501504000000 beta2 25 1 6 [15, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p15p6p1 (sumConsEq coef2p15p6p2 (sumConsEq coef2p15p6p3 (sumConsEq coef2p15p6p4 (sumConsEq coef2p15p6p5 (sumConsEq coef2p15p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p15p7 : classSum 304888344611713860501504000000 beta2 26 6 7 [15, 7] = 0 := by
    have coef2p15p7p1 : classSum 304888344611713860501504000000 beta2 25 5 1 [15, 7, 1] = 0 := by
      decide +kernel
    have coef2p15p7p2 : classSum 304888344611713860501504000000 beta2 25 4 2 [15, 7, 2] = 0 := by
      decide +kernel
    have coef2p15p7p3 : classSum 304888344611713860501504000000 beta2 25 3 3 [15, 7, 3] = 0 := by
      decide +kernel
    have coef2p15p7p4 : classSum 304888344611713860501504000000 beta2 25 2 4 [15, 7, 4] = 0 := by
      decide +kernel
    have coef2p15p7p5 : classSum 304888344611713860501504000000 beta2 25 1 5 [15, 7, 5] = 0 := by
      decide +kernel
    have coef2p15p7p6 : classSum 304888344611713860501504000000 beta2 25 0 6 [15, 7, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 5 1 [15, 7, 1], classSum 304888344611713860501504000000 beta2 25 4 2 [15, 7, 2], classSum 304888344611713860501504000000 beta2 25 3 3 [15, 7, 3], classSum 304888344611713860501504000000 beta2 25 2 4 [15, 7, 4], classSum 304888344611713860501504000000 beta2 25 1 5 [15, 7, 5], classSum 304888344611713860501504000000 beta2 25 0 6 [15, 7, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p15p7p1 (sumConsEq coef2p15p7p2 (sumConsEq coef2p15p7p3 (sumConsEq coef2p15p7p4 (sumConsEq coef2p15p7p5 (sumConsEq coef2p15p7p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p15p8 : classSum 304888344611713860501504000000 beta2 26 5 8 [15, 8] = 0 := by
    decide +kernel
  have coef2p15p9 : classSum 304888344611713860501504000000 beta2 26 4 9 [15, 9] = 0 := by
    decide +kernel
  have coef2p15p10 : classSum 304888344611713860501504000000 beta2 26 3 10 [15, 10] = 0 := by
    decide +kernel
  have coef2p15p11 : classSum 304888344611713860501504000000 beta2 26 2 11 [15, 11] = 0 := by
    decide +kernel
  have coef2p15p12 : classSum 304888344611713860501504000000 beta2 26 1 12 [15, 12] = 0 := by
    decide +kernel
  have coef2p15p13 : classSum 304888344611713860501504000000 beta2 26 0 13 [15, 13] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 12 1 [15, 1], classSum 304888344611713860501504000000 beta2 26 11 2 [15, 2], classSum 304888344611713860501504000000 beta2 26 10 3 [15, 3], classSum 304888344611713860501504000000 beta2 26 9 4 [15, 4], classSum 304888344611713860501504000000 beta2 26 8 5 [15, 5], classSum 304888344611713860501504000000 beta2 26 7 6 [15, 6], classSum 304888344611713860501504000000 beta2 26 6 7 [15, 7], classSum 304888344611713860501504000000 beta2 26 5 8 [15, 8], classSum 304888344611713860501504000000 beta2 26 4 9 [15, 9], classSum 304888344611713860501504000000 beta2 26 3 10 [15, 10], classSum 304888344611713860501504000000 beta2 26 2 11 [15, 11], classSum 304888344611713860501504000000 beta2 26 1 12 [15, 12], classSum 304888344611713860501504000000 beta2 26 0 13 [15, 13]] : List ℤ).sum = 0
  refine (sumConsEq coef2p15p1 (sumConsEq coef2p15p2 (sumConsEq coef2p15p3 (sumConsEq coef2p15p4 (sumConsEq coef2p15p5 (sumConsEq coef2p15p6 (sumConsEq coef2p15p7 (sumConsEq coef2p15p8 (sumConsEq coef2p15p9 (sumConsEq coef2p15p10 (sumConsEq coef2p15p11 (sumConsEq coef2p15p12 (sumConsEq coef2p15p13 (show ([] : List ℤ).sum = [].sum from rfl)))))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p16 :
    classSum 304888344611713860501504000000 beta2 27 12 16 [16] = 0 := by
  have coef2p16p1 : classSum 304888344611713860501504000000 beta2 26 11 1 [16, 1] = 0 := by
    decide +kernel
  have coef2p16p2 : classSum 304888344611713860501504000000 beta2 26 10 2 [16, 2] = 0 := by
    decide +kernel
  have coef2p16p3 : classSum 304888344611713860501504000000 beta2 26 9 3 [16, 3] = 0 := by
    have coef2p16p3p1 : classSum 304888344611713860501504000000 beta2 25 8 1 [16, 3, 1] = 0 := by
      decide +kernel
    have coef2p16p3p2 : classSum 304888344611713860501504000000 beta2 25 7 2 [16, 3, 2] = 0 := by
      decide +kernel
    have coef2p16p3p3 : classSum 304888344611713860501504000000 beta2 25 6 3 [16, 3, 3] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 8 1 [16, 3, 1], classSum 304888344611713860501504000000 beta2 25 7 2 [16, 3, 2], classSum 304888344611713860501504000000 beta2 25 6 3 [16, 3, 3]] : List ℤ).sum = 0
    refine (sumConsEq coef2p16p3p1 (sumConsEq coef2p16p3p2 (sumConsEq coef2p16p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p16p4 : classSum 304888344611713860501504000000 beta2 26 8 4 [16, 4] = 0 := by
    have coef2p16p4p1 : classSum 304888344611713860501504000000 beta2 25 7 1 [16, 4, 1] = 0 := by
      decide +kernel
    have coef2p16p4p2 : classSum 304888344611713860501504000000 beta2 25 6 2 [16, 4, 2] = 0 := by
      decide +kernel
    have coef2p16p4p3 : classSum 304888344611713860501504000000 beta2 25 5 3 [16, 4, 3] = 0 := by
      decide +kernel
    have coef2p16p4p4 : classSum 304888344611713860501504000000 beta2 25 4 4 [16, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 7 1 [16, 4, 1], classSum 304888344611713860501504000000 beta2 25 6 2 [16, 4, 2], classSum 304888344611713860501504000000 beta2 25 5 3 [16, 4, 3], classSum 304888344611713860501504000000 beta2 25 4 4 [16, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef2p16p4p1 (sumConsEq coef2p16p4p2 (sumConsEq coef2p16p4p3 (sumConsEq coef2p16p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p16p5 : classSum 304888344611713860501504000000 beta2 26 7 5 [16, 5] = 0 := by
    have coef2p16p5p1 : classSum 304888344611713860501504000000 beta2 25 6 1 [16, 5, 1] = 0 := by
      decide +kernel
    have coef2p16p5p2 : classSum 304888344611713860501504000000 beta2 25 5 2 [16, 5, 2] = 0 := by
      decide +kernel
    have coef2p16p5p3 : classSum 304888344611713860501504000000 beta2 25 4 3 [16, 5, 3] = 0 := by
      decide +kernel
    have coef2p16p5p4 : classSum 304888344611713860501504000000 beta2 25 3 4 [16, 5, 4] = 0 := by
      decide +kernel
    have coef2p16p5p5 : classSum 304888344611713860501504000000 beta2 25 2 5 [16, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 6 1 [16, 5, 1], classSum 304888344611713860501504000000 beta2 25 5 2 [16, 5, 2], classSum 304888344611713860501504000000 beta2 25 4 3 [16, 5, 3], classSum 304888344611713860501504000000 beta2 25 3 4 [16, 5, 4], classSum 304888344611713860501504000000 beta2 25 2 5 [16, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef2p16p5p1 (sumConsEq coef2p16p5p2 (sumConsEq coef2p16p5p3 (sumConsEq coef2p16p5p4 (sumConsEq coef2p16p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p16p6 : classSum 304888344611713860501504000000 beta2 26 6 6 [16, 6] = 0 := by
    have coef2p16p6p1 : classSum 304888344611713860501504000000 beta2 25 5 1 [16, 6, 1] = 0 := by
      decide +kernel
    have coef2p16p6p2 : classSum 304888344611713860501504000000 beta2 25 4 2 [16, 6, 2] = 0 := by
      decide +kernel
    have coef2p16p6p3 : classSum 304888344611713860501504000000 beta2 25 3 3 [16, 6, 3] = 0 := by
      decide +kernel
    have coef2p16p6p4 : classSum 304888344611713860501504000000 beta2 25 2 4 [16, 6, 4] = 0 := by
      decide +kernel
    have coef2p16p6p5 : classSum 304888344611713860501504000000 beta2 25 1 5 [16, 6, 5] = 0 := by
      decide +kernel
    have coef2p16p6p6 : classSum 304888344611713860501504000000 beta2 25 0 6 [16, 6, 6] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 5 1 [16, 6, 1], classSum 304888344611713860501504000000 beta2 25 4 2 [16, 6, 2], classSum 304888344611713860501504000000 beta2 25 3 3 [16, 6, 3], classSum 304888344611713860501504000000 beta2 25 2 4 [16, 6, 4], classSum 304888344611713860501504000000 beta2 25 1 5 [16, 6, 5], classSum 304888344611713860501504000000 beta2 25 0 6 [16, 6, 6]] : List ℤ).sum = 0
    refine (sumConsEq coef2p16p6p1 (sumConsEq coef2p16p6p2 (sumConsEq coef2p16p6p3 (sumConsEq coef2p16p6p4 (sumConsEq coef2p16p6p5 (sumConsEq coef2p16p6p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
    decide
  have coef2p16p7 : classSum 304888344611713860501504000000 beta2 26 5 7 [16, 7] = 0 := by
    decide +kernel
  have coef2p16p8 : classSum 304888344611713860501504000000 beta2 26 4 8 [16, 8] = 0 := by
    decide +kernel
  have coef2p16p9 : classSum 304888344611713860501504000000 beta2 26 3 9 [16, 9] = 0 := by
    decide +kernel
  have coef2p16p10 : classSum 304888344611713860501504000000 beta2 26 2 10 [16, 10] = 0 := by
    decide +kernel
  have coef2p16p11 : classSum 304888344611713860501504000000 beta2 26 1 11 [16, 11] = 0 := by
    decide +kernel
  have coef2p16p12 : classSum 304888344611713860501504000000 beta2 26 0 12 [16, 12] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 11 1 [16, 1], classSum 304888344611713860501504000000 beta2 26 10 2 [16, 2], classSum 304888344611713860501504000000 beta2 26 9 3 [16, 3], classSum 304888344611713860501504000000 beta2 26 8 4 [16, 4], classSum 304888344611713860501504000000 beta2 26 7 5 [16, 5], classSum 304888344611713860501504000000 beta2 26 6 6 [16, 6], classSum 304888344611713860501504000000 beta2 26 5 7 [16, 7], classSum 304888344611713860501504000000 beta2 26 4 8 [16, 8], classSum 304888344611713860501504000000 beta2 26 3 9 [16, 9], classSum 304888344611713860501504000000 beta2 26 2 10 [16, 10], classSum 304888344611713860501504000000 beta2 26 1 11 [16, 11], classSum 304888344611713860501504000000 beta2 26 0 12 [16, 12]] : List ℤ).sum = 0
  refine (sumConsEq coef2p16p1 (sumConsEq coef2p16p2 (sumConsEq coef2p16p3 (sumConsEq coef2p16p4 (sumConsEq coef2p16p5 (sumConsEq coef2p16p6 (sumConsEq coef2p16p7 (sumConsEq coef2p16p8 (sumConsEq coef2p16p9 (sumConsEq coef2p16p10 (sumConsEq coef2p16p11 (sumConsEq coef2p16p12 (show ([] : List ℤ).sum = [].sum from rfl))))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p17 :
    classSum 304888344611713860501504000000 beta2 27 11 17 [17] = 0 := by
  have coef2p17p1 : classSum 304888344611713860501504000000 beta2 26 10 1 [17, 1] = 0 := by
    decide +kernel
  have coef2p17p2 : classSum 304888344611713860501504000000 beta2 26 9 2 [17, 2] = 0 := by
    decide +kernel
  have coef2p17p3 : classSum 304888344611713860501504000000 beta2 26 8 3 [17, 3] = 0 := by
    have coef2p17p3p1 : classSum 304888344611713860501504000000 beta2 25 7 1 [17, 3, 1] = 0 := by
      decide +kernel
    have coef2p17p3p2 : classSum 304888344611713860501504000000 beta2 25 6 2 [17, 3, 2] = 0 := by
      decide +kernel
    have coef2p17p3p3 : classSum 304888344611713860501504000000 beta2 25 5 3 [17, 3, 3] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 7 1 [17, 3, 1], classSum 304888344611713860501504000000 beta2 25 6 2 [17, 3, 2], classSum 304888344611713860501504000000 beta2 25 5 3 [17, 3, 3]] : List ℤ).sum = 0
    refine (sumConsEq coef2p17p3p1 (sumConsEq coef2p17p3p2 (sumConsEq coef2p17p3p3 (show ([] : List ℤ).sum = [].sum from rfl)))).trans ?_
    decide
  have coef2p17p4 : classSum 304888344611713860501504000000 beta2 26 7 4 [17, 4] = 0 := by
    have coef2p17p4p1 : classSum 304888344611713860501504000000 beta2 25 6 1 [17, 4, 1] = 0 := by
      decide +kernel
    have coef2p17p4p2 : classSum 304888344611713860501504000000 beta2 25 5 2 [17, 4, 2] = 0 := by
      decide +kernel
    have coef2p17p4p3 : classSum 304888344611713860501504000000 beta2 25 4 3 [17, 4, 3] = 0 := by
      decide +kernel
    have coef2p17p4p4 : classSum 304888344611713860501504000000 beta2 25 3 4 [17, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 6 1 [17, 4, 1], classSum 304888344611713860501504000000 beta2 25 5 2 [17, 4, 2], classSum 304888344611713860501504000000 beta2 25 4 3 [17, 4, 3], classSum 304888344611713860501504000000 beta2 25 3 4 [17, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef2p17p4p1 (sumConsEq coef2p17p4p2 (sumConsEq coef2p17p4p3 (sumConsEq coef2p17p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p17p5 : classSum 304888344611713860501504000000 beta2 26 6 5 [17, 5] = 0 := by
    have coef2p17p5p1 : classSum 304888344611713860501504000000 beta2 25 5 1 [17, 5, 1] = 0 := by
      decide +kernel
    have coef2p17p5p2 : classSum 304888344611713860501504000000 beta2 25 4 2 [17, 5, 2] = 0 := by
      decide +kernel
    have coef2p17p5p3 : classSum 304888344611713860501504000000 beta2 25 3 3 [17, 5, 3] = 0 := by
      decide +kernel
    have coef2p17p5p4 : classSum 304888344611713860501504000000 beta2 25 2 4 [17, 5, 4] = 0 := by
      decide +kernel
    have coef2p17p5p5 : classSum 304888344611713860501504000000 beta2 25 1 5 [17, 5, 5] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 5 1 [17, 5, 1], classSum 304888344611713860501504000000 beta2 25 4 2 [17, 5, 2], classSum 304888344611713860501504000000 beta2 25 3 3 [17, 5, 3], classSum 304888344611713860501504000000 beta2 25 2 4 [17, 5, 4], classSum 304888344611713860501504000000 beta2 25 1 5 [17, 5, 5]] : List ℤ).sum = 0
    refine (sumConsEq coef2p17p5p1 (sumConsEq coef2p17p5p2 (sumConsEq coef2p17p5p3 (sumConsEq coef2p17p5p4 (sumConsEq coef2p17p5p5 (show ([] : List ℤ).sum = [].sum from rfl)))))).trans ?_
    decide
  have coef2p17p6 : classSum 304888344611713860501504000000 beta2 26 5 6 [17, 6] = 0 := by
    decide +kernel
  have coef2p17p7 : classSum 304888344611713860501504000000 beta2 26 4 7 [17, 7] = 0 := by
    decide +kernel
  have coef2p17p8 : classSum 304888344611713860501504000000 beta2 26 3 8 [17, 8] = 0 := by
    decide +kernel
  have coef2p17p9 : classSum 304888344611713860501504000000 beta2 26 2 9 [17, 9] = 0 := by
    decide +kernel
  have coef2p17p10 : classSum 304888344611713860501504000000 beta2 26 1 10 [17, 10] = 0 := by
    decide +kernel
  have coef2p17p11 : classSum 304888344611713860501504000000 beta2 26 0 11 [17, 11] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 10 1 [17, 1], classSum 304888344611713860501504000000 beta2 26 9 2 [17, 2], classSum 304888344611713860501504000000 beta2 26 8 3 [17, 3], classSum 304888344611713860501504000000 beta2 26 7 4 [17, 4], classSum 304888344611713860501504000000 beta2 26 6 5 [17, 5], classSum 304888344611713860501504000000 beta2 26 5 6 [17, 6], classSum 304888344611713860501504000000 beta2 26 4 7 [17, 7], classSum 304888344611713860501504000000 beta2 26 3 8 [17, 8], classSum 304888344611713860501504000000 beta2 26 2 9 [17, 9], classSum 304888344611713860501504000000 beta2 26 1 10 [17, 10], classSum 304888344611713860501504000000 beta2 26 0 11 [17, 11]] : List ℤ).sum = 0
  refine (sumConsEq coef2p17p1 (sumConsEq coef2p17p2 (sumConsEq coef2p17p3 (sumConsEq coef2p17p4 (sumConsEq coef2p17p5 (sumConsEq coef2p17p6 (sumConsEq coef2p17p7 (sumConsEq coef2p17p8 (sumConsEq coef2p17p9 (sumConsEq coef2p17p10 (sumConsEq coef2p17p11 (show ([] : List ℤ).sum = [].sum from rfl)))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p18 :
    classSum 304888344611713860501504000000 beta2 27 10 18 [18] = 0 := by
  have coef2p18p1 : classSum 304888344611713860501504000000 beta2 26 9 1 [18, 1] = 0 := by
    decide +kernel
  have coef2p18p2 : classSum 304888344611713860501504000000 beta2 26 8 2 [18, 2] = 0 := by
    decide +kernel
  have coef2p18p3 : classSum 304888344611713860501504000000 beta2 26 7 3 [18, 3] = 0 := by
    decide +kernel
  have coef2p18p4 : classSum 304888344611713860501504000000 beta2 26 6 4 [18, 4] = 0 := by
    have coef2p18p4p1 : classSum 304888344611713860501504000000 beta2 25 5 1 [18, 4, 1] = 0 := by
      decide +kernel
    have coef2p18p4p2 : classSum 304888344611713860501504000000 beta2 25 4 2 [18, 4, 2] = 0 := by
      decide +kernel
    have coef2p18p4p3 : classSum 304888344611713860501504000000 beta2 25 3 3 [18, 4, 3] = 0 := by
      decide +kernel
    have coef2p18p4p4 : classSum 304888344611713860501504000000 beta2 25 2 4 [18, 4, 4] = 0 := by
      decide +kernel
    change ([classSum 304888344611713860501504000000 beta2 25 5 1 [18, 4, 1], classSum 304888344611713860501504000000 beta2 25 4 2 [18, 4, 2], classSum 304888344611713860501504000000 beta2 25 3 3 [18, 4, 3], classSum 304888344611713860501504000000 beta2 25 2 4 [18, 4, 4]] : List ℤ).sum = 0
    refine (sumConsEq coef2p18p4p1 (sumConsEq coef2p18p4p2 (sumConsEq coef2p18p4p3 (sumConsEq coef2p18p4p4 (show ([] : List ℤ).sum = [].sum from rfl))))).trans ?_
    decide
  have coef2p18p5 : classSum 304888344611713860501504000000 beta2 26 5 5 [18, 5] = 0 := by
    decide +kernel
  have coef2p18p6 : classSum 304888344611713860501504000000 beta2 26 4 6 [18, 6] = 0 := by
    decide +kernel
  have coef2p18p7 : classSum 304888344611713860501504000000 beta2 26 3 7 [18, 7] = 0 := by
    decide +kernel
  have coef2p18p8 : classSum 304888344611713860501504000000 beta2 26 2 8 [18, 8] = 0 := by
    decide +kernel
  have coef2p18p9 : classSum 304888344611713860501504000000 beta2 26 1 9 [18, 9] = 0 := by
    decide +kernel
  have coef2p18p10 : classSum 304888344611713860501504000000 beta2 26 0 10 [18, 10] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 9 1 [18, 1], classSum 304888344611713860501504000000 beta2 26 8 2 [18, 2], classSum 304888344611713860501504000000 beta2 26 7 3 [18, 3], classSum 304888344611713860501504000000 beta2 26 6 4 [18, 4], classSum 304888344611713860501504000000 beta2 26 5 5 [18, 5], classSum 304888344611713860501504000000 beta2 26 4 6 [18, 6], classSum 304888344611713860501504000000 beta2 26 3 7 [18, 7], classSum 304888344611713860501504000000 beta2 26 2 8 [18, 8], classSum 304888344611713860501504000000 beta2 26 1 9 [18, 9], classSum 304888344611713860501504000000 beta2 26 0 10 [18, 10]] : List ℤ).sum = 0
  refine (sumConsEq coef2p18p1 (sumConsEq coef2p18p2 (sumConsEq coef2p18p3 (sumConsEq coef2p18p4 (sumConsEq coef2p18p5 (sumConsEq coef2p18p6 (sumConsEq coef2p18p7 (sumConsEq coef2p18p8 (sumConsEq coef2p18p9 (sumConsEq coef2p18p10 (show ([] : List ℤ).sum = [].sum from rfl))))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p19 :
    classSum 304888344611713860501504000000 beta2 27 9 19 [19] = 0 := by
  have coef2p19p1 : classSum 304888344611713860501504000000 beta2 26 8 1 [19, 1] = 0 := by
    decide +kernel
  have coef2p19p2 : classSum 304888344611713860501504000000 beta2 26 7 2 [19, 2] = 0 := by
    decide +kernel
  have coef2p19p3 : classSum 304888344611713860501504000000 beta2 26 6 3 [19, 3] = 0 := by
    decide +kernel
  have coef2p19p4 : classSum 304888344611713860501504000000 beta2 26 5 4 [19, 4] = 0 := by
    decide +kernel
  have coef2p19p5 : classSum 304888344611713860501504000000 beta2 26 4 5 [19, 5] = 0 := by
    decide +kernel
  have coef2p19p6 : classSum 304888344611713860501504000000 beta2 26 3 6 [19, 6] = 0 := by
    decide +kernel
  have coef2p19p7 : classSum 304888344611713860501504000000 beta2 26 2 7 [19, 7] = 0 := by
    decide +kernel
  have coef2p19p8 : classSum 304888344611713860501504000000 beta2 26 1 8 [19, 8] = 0 := by
    decide +kernel
  have coef2p19p9 : classSum 304888344611713860501504000000 beta2 26 0 9 [19, 9] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 8 1 [19, 1], classSum 304888344611713860501504000000 beta2 26 7 2 [19, 2], classSum 304888344611713860501504000000 beta2 26 6 3 [19, 3], classSum 304888344611713860501504000000 beta2 26 5 4 [19, 4], classSum 304888344611713860501504000000 beta2 26 4 5 [19, 5], classSum 304888344611713860501504000000 beta2 26 3 6 [19, 6], classSum 304888344611713860501504000000 beta2 26 2 7 [19, 7], classSum 304888344611713860501504000000 beta2 26 1 8 [19, 8], classSum 304888344611713860501504000000 beta2 26 0 9 [19, 9]] : List ℤ).sum = 0
  refine (sumConsEq coef2p19p1 (sumConsEq coef2p19p2 (sumConsEq coef2p19p3 (sumConsEq coef2p19p4 (sumConsEq coef2p19p5 (sumConsEq coef2p19p6 (sumConsEq coef2p19p7 (sumConsEq coef2p19p8 (sumConsEq coef2p19p9 (show ([] : List ℤ).sum = [].sum from rfl)))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p20 :
    classSum 304888344611713860501504000000 beta2 27 8 20 [20] = 0 := by
  have coef2p20p1 : classSum 304888344611713860501504000000 beta2 26 7 1 [20, 1] = 0 := by
    decide +kernel
  have coef2p20p2 : classSum 304888344611713860501504000000 beta2 26 6 2 [20, 2] = 0 := by
    decide +kernel
  have coef2p20p3 : classSum 304888344611713860501504000000 beta2 26 5 3 [20, 3] = 0 := by
    decide +kernel
  have coef2p20p4 : classSum 304888344611713860501504000000 beta2 26 4 4 [20, 4] = 0 := by
    decide +kernel
  have coef2p20p5 : classSum 304888344611713860501504000000 beta2 26 3 5 [20, 5] = 0 := by
    decide +kernel
  have coef2p20p6 : classSum 304888344611713860501504000000 beta2 26 2 6 [20, 6] = 0 := by
    decide +kernel
  have coef2p20p7 : classSum 304888344611713860501504000000 beta2 26 1 7 [20, 7] = 0 := by
    decide +kernel
  have coef2p20p8 : classSum 304888344611713860501504000000 beta2 26 0 8 [20, 8] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 7 1 [20, 1], classSum 304888344611713860501504000000 beta2 26 6 2 [20, 2], classSum 304888344611713860501504000000 beta2 26 5 3 [20, 3], classSum 304888344611713860501504000000 beta2 26 4 4 [20, 4], classSum 304888344611713860501504000000 beta2 26 3 5 [20, 5], classSum 304888344611713860501504000000 beta2 26 2 6 [20, 6], classSum 304888344611713860501504000000 beta2 26 1 7 [20, 7], classSum 304888344611713860501504000000 beta2 26 0 8 [20, 8]] : List ℤ).sum = 0
  refine (sumConsEq coef2p20p1 (sumConsEq coef2p20p2 (sumConsEq coef2p20p3 (sumConsEq coef2p20p4 (sumConsEq coef2p20p5 (sumConsEq coef2p20p6 (sumConsEq coef2p20p7 (sumConsEq coef2p20p8 (show ([] : List ℤ).sum = [].sum from rfl))))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p21 :
    classSum 304888344611713860501504000000 beta2 27 7 21 [21] = 0 := by
  have coef2p21p1 : classSum 304888344611713860501504000000 beta2 26 6 1 [21, 1] = 0 := by
    decide +kernel
  have coef2p21p2 : classSum 304888344611713860501504000000 beta2 26 5 2 [21, 2] = 0 := by
    decide +kernel
  have coef2p21p3 : classSum 304888344611713860501504000000 beta2 26 4 3 [21, 3] = 0 := by
    decide +kernel
  have coef2p21p4 : classSum 304888344611713860501504000000 beta2 26 3 4 [21, 4] = 0 := by
    decide +kernel
  have coef2p21p5 : classSum 304888344611713860501504000000 beta2 26 2 5 [21, 5] = 0 := by
    decide +kernel
  have coef2p21p6 : classSum 304888344611713860501504000000 beta2 26 1 6 [21, 6] = 0 := by
    decide +kernel
  have coef2p21p7 : classSum 304888344611713860501504000000 beta2 26 0 7 [21, 7] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 6 1 [21, 1], classSum 304888344611713860501504000000 beta2 26 5 2 [21, 2], classSum 304888344611713860501504000000 beta2 26 4 3 [21, 3], classSum 304888344611713860501504000000 beta2 26 3 4 [21, 4], classSum 304888344611713860501504000000 beta2 26 2 5 [21, 5], classSum 304888344611713860501504000000 beta2 26 1 6 [21, 6], classSum 304888344611713860501504000000 beta2 26 0 7 [21, 7]] : List ℤ).sum = 0
  refine (sumConsEq coef2p21p1 (sumConsEq coef2p21p2 (sumConsEq coef2p21p3 (sumConsEq coef2p21p4 (sumConsEq coef2p21p5 (sumConsEq coef2p21p6 (sumConsEq coef2p21p7 (show ([] : List ℤ).sum = [].sum from rfl)))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p22 :
    classSum 304888344611713860501504000000 beta2 27 6 22 [22] = 0 := by
  have coef2p22p1 : classSum 304888344611713860501504000000 beta2 26 5 1 [22, 1] = 0 := by
    decide +kernel
  have coef2p22p2 : classSum 304888344611713860501504000000 beta2 26 4 2 [22, 2] = 0 := by
    decide +kernel
  have coef2p22p3 : classSum 304888344611713860501504000000 beta2 26 3 3 [22, 3] = 0 := by
    decide +kernel
  have coef2p22p4 : classSum 304888344611713860501504000000 beta2 26 2 4 [22, 4] = 0 := by
    decide +kernel
  have coef2p22p5 : classSum 304888344611713860501504000000 beta2 26 1 5 [22, 5] = 0 := by
    decide +kernel
  have coef2p22p6 : classSum 304888344611713860501504000000 beta2 26 0 6 [22, 6] = 0 := by
    decide +kernel
  change ([classSum 304888344611713860501504000000 beta2 26 5 1 [22, 1], classSum 304888344611713860501504000000 beta2 26 4 2 [22, 2], classSum 304888344611713860501504000000 beta2 26 3 3 [22, 3], classSum 304888344611713860501504000000 beta2 26 2 4 [22, 4], classSum 304888344611713860501504000000 beta2 26 1 5 [22, 5], classSum 304888344611713860501504000000 beta2 26 0 6 [22, 6]] : List ℤ).sum = 0
  refine (sumConsEq coef2p22p1 (sumConsEq coef2p22p2 (sumConsEq coef2p22p3 (sumConsEq coef2p22p4 (sumConsEq coef2p22p5 (sumConsEq coef2p22p6 (show ([] : List ℤ).sum = [].sum from rfl))))))).trans ?_
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p23 :
    classSum 304888344611713860501504000000 beta2 27 5 23 [23] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p24 :
    classSum 304888344611713860501504000000 beta2 27 4 24 [24] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p25 :
    classSum 304888344611713860501504000000 beta2 27 3 25 [25] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p26 :
    classSum 304888344611713860501504000000 beta2 27 2 26 [26] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p27 :
    classSum 304888344611713860501504000000 beta2 27 1 27 [27] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2p28 :
    classSum 304888344611713860501504000000 beta2 27 0 28 [28] = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem coef2 :
    classSum 304888344611713860501504000000 beta2 28 28 28 [] = 609776689223427721003008000000 := by
  change ([classSum 304888344611713860501504000000 beta2 27 27 1 [1], classSum 304888344611713860501504000000 beta2 27 26 2 [2], classSum 304888344611713860501504000000 beta2 27 25 3 [3], classSum 304888344611713860501504000000 beta2 27 24 4 [4], classSum 304888344611713860501504000000 beta2 27 23 5 [5], classSum 304888344611713860501504000000 beta2 27 22 6 [6], classSum 304888344611713860501504000000 beta2 27 21 7 [7], classSum 304888344611713860501504000000 beta2 27 20 8 [8], classSum 304888344611713860501504000000 beta2 27 19 9 [9], classSum 304888344611713860501504000000 beta2 27 18 10 [10], classSum 304888344611713860501504000000 beta2 27 17 11 [11], classSum 304888344611713860501504000000 beta2 27 16 12 [12], classSum 304888344611713860501504000000 beta2 27 15 13 [13], classSum 304888344611713860501504000000 beta2 27 14 14 [14], classSum 304888344611713860501504000000 beta2 27 13 15 [15], classSum 304888344611713860501504000000 beta2 27 12 16 [16], classSum 304888344611713860501504000000 beta2 27 11 17 [17], classSum 304888344611713860501504000000 beta2 27 10 18 [18], classSum 304888344611713860501504000000 beta2 27 9 19 [19], classSum 304888344611713860501504000000 beta2 27 8 20 [20], classSum 304888344611713860501504000000 beta2 27 7 21 [21], classSum 304888344611713860501504000000 beta2 27 6 22 [22], classSum 304888344611713860501504000000 beta2 27 5 23 [23], classSum 304888344611713860501504000000 beta2 27 4 24 [24], classSum 304888344611713860501504000000 beta2 27 3 25 [25], classSum 304888344611713860501504000000 beta2 27 2 26 [26], classSum 304888344611713860501504000000 beta2 27 1 27 [27], classSum 304888344611713860501504000000 beta2 27 0 28 [28]] : List ℤ).sum = 609776689223427721003008000000
  refine (sumConsEq coef2p1 (sumConsEq coef2p2 (sumConsEq coef2p3 (sumConsEq coef2p4 (sumConsEq coef2p5 (sumConsEq coef2p6 (sumConsEq coef2p7 (sumConsEq coef2p8 (sumConsEq coef2p9 (sumConsEq coef2p10 (sumConsEq coef2p11 (sumConsEq coef2p12 (sumConsEq coef2p13 (sumConsEq coef2p14 (sumConsEq coef2p15 (sumConsEq coef2p16 (sumConsEq coef2p17 (sumConsEq coef2p18 (sumConsEq coef2p19 (sumConsEq coef2p20 (sumConsEq coef2p21 (sumConsEq coef2p22 (sumConsEq coef2p23 (sumConsEq coef2p24 (sumConsEq coef2p25 (sumConsEq coef2p26 (sumConsEq coef2p27 (sumConsEq coef2p28 (show ([] : List ℤ).sum = [].sum from rfl))))))))))))))))))))))))))))).trans ?_
  decide

private theorem shift2 : shiftedCoefficient 4 3 parts 2 = 2 := by
  change (↑(classSum 304888344611713860501504000000 beta2 28 28 28 []) : ℚ) / 304888344611713860501504000000 = 2
  rw [coef2]
  norm_num

end KroneckerBlockCertificate

open KroneckerBlockCertificate in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_17054_c2.main) :=
  disproofOfValley shift0 shift1 shift2

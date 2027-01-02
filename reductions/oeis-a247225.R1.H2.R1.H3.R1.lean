import OMAReductions.R_oeis_a247225_R1_H2_R1
import Mathlib
open OMA.S_oeis_a247225

namespace OMA.R_oeis_a247225_R1_H2_R1_H3_R1

namespace Cert247

private def good (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
    Nat.gcd m (l.getD 0 0 * l.getD 1 0) = 1 ∧ m ∉ l)

private def check (l : List ℕ) (m : ℕ) : Bool :=
  good l m && ((List.range m).all fun j => !(good l j))

private lemma checked {l : List ℕ} {m : ℕ} (h : check l m) : next l = m := by
  simp only [check,good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,List.mem_range] at h
  obtain ⟨⟨hp,hg,hc,hf⟩,hl⟩ := h
  unfold OMA.S_oeis_a247225.next
  apply le_antisymm
  · exact Nat.sInf_le ⟨hp,hf,hg,hc⟩
  · refine le_csInf ⟨m,hp,hf,hg,hc⟩ ?_
    rintro j ⟨hj,hf',hg',hc'⟩
    exact le_of_not_gt fun ht => hl j ht ⟨hj,hg',hc',hf'⟩

private def safe (l : List ℕ) (r : ℕ) : Bool :=
  decide (0 < r ∧ 2^r ∉ l) &&
    (List.range (2^r)).all fun m =>
      !decide (0 < m ∧ m%2 = 1 ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
        Nat.gcd m (l.getD 0 0 * l.getD 1 0) = 1 ∧ m ∉ l) ||
      (let d := if m = 51 then 3 else m/3
       let e : ℕ := if m = 51 then 4 else 1
       decide (0 < d ∧ d ∣ m ∧ 0 < e ∧ 2^e*d < m ∧ 2^e*d ∉ l))

private def Pass (l : List ℕ) : Prop := ∀ m : ℕ, 0 < m → Odd m → m ∉ l →
    1 < Nat.gcd m (l.getD 2 0) → Nat.Coprime m (l.getD 0 0 * l.getD 1 0) →
    ∃ d r : ℕ, 0 < d ∧ d ∣ m ∧ 0 < r ∧ 2^r*d < m ∧ 2^r*d ∉ l

private lemma passed {l : List ℕ} {r : ℕ} (h : safe l r) : Pass l := by
  intro m hm ho hnew hg hc
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
  rcases lt_or_ge m (2^r) with hl|hl
  · have he := (h.2 m hl).resolve_left (not_not.mpr
      ⟨hm,Nat.odd_iff.mp ho,hg,hc.gcd_eq_one,hnew⟩)
    exact ⟨if m = 51 then 3 else m/3,if m = 51 then 4 else 1,he⟩
  · have hp : Even (2^r) := even_iff_two_dvd.mpr (dvd_pow_self _ h.1.1.ne')
    refine ⟨1,r,by decide,one_dvd _,h.1.1,?_,by rw [mul_one];exact h.1.2⟩
    rw [mul_one]
    exact lt_of_le_of_ne hl (fun he => (Nat.not_even_iff_odd.mpr ho) (he ▸ hp))

private abbrev Row := ℕ × ℕ × ℕ × ℕ
private def walk (l : List ℕ) : List Row → Bool
  | [] => true
  | (r,x,y,z)::s => safe l r && check l x && check (x::l) y &&
      check (y::x::l) z && walk (z::y::x::l) s

private lemma sound (s : List Row) (b : ℕ) (h : walk (terms (3*b)) s) :
    ∀ n : ℕ, b ≤ n → n < b+s.length → Pass (terms (3*n)) := by
  induction s generalizing b with
  | nil => simp; intros; omega
  | cons row s ih =>
    obtain ⟨r,x,y,z⟩ := row
    rw [walk] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hr,hx⟩,hy⟩,hz⟩,hs⟩ := h
    intro n hn hi
    rw [List.length_cons] at hi
    rcases hn.eq_or_lt with e|e
    · subst n
      exact passed hr
    have step : terms (3*(b+1)) = z::y::x::terms (3*b) := by
      rw [show 3*(b+1) = 3*b+1+1+1 by omega,terms,terms,terms,checked hx,checked hy,checked hz]
    exact ih (b+1) (by rw [step];exact hs) n (by omega) (by omega)

private def rows : List Row := [(2,4,9,25),
  (3,8,21,55),
  (4,16,7,11),
  (5,6,35,121),
  (5,12,49,143),
  (5,10,63,13),
  (5,20,27,91),
  (5,22,15,119),
  (5,26,33,17),
  (5,14,39,85),
  (5,28,57,65),
  (5,32,19,45),
  (6,34,133,69),
  (6,40,77,23),
  (6,18,175,253),
  (6,24,95,161),
  (6,36,125,203),
  (6,38,75,29),
  (6,44,51,145),
  (6,46,81,155),
  (6,52,87,31),
  (6,50,99,217),
  (6,58,111,245),
  (6,62,37,105),
  (6,64,407,93),
  (7,56,185,117),
  (7,68,115,123),
  (7,74,215,41),
  (7,42,43,205),
  (7,48,301,235),
  (7,54,259,47),
  (7,30,287,517),
  (7,60,343,187),
  (7,72,329,209),
  (7,78,371,275),
  (7,76,53,135),
  (7,82,583,129),
  (7,70,319,141),
  (7,80,341,147),
  (7,86,403,153),
  (7,88,169,159),
  (7,92,221,165),
  (7,94,247,177),
  (7,98,299,59),
  (7,66,325,413),
  (7,96,265,427),
  (7,102,295,61),
  (7,84,335,671),
  (7,104,67,183),
  (7,100,469,171),
  (7,106,385,201),
  (7,116,305,189),
  (7,118,355,207),
  (7,112,71,195),
  (7,122,497,219),
  (7,110,553,73),
  (7,90,79,511),
  (7,108,395,539),
  (7,114,365,451),
  (7,124,225,473),
  (7,128,213,559),
  (8,134,231,377),
  (8,136,237,455),
  (8,142,243,415),
  (8,146,261,83),
  (8,130,267,581),
  (8,148,89,249),
  (8,140,979,279),
  (8,152,445,273),
  (8,158,425,291),
  (8,154,289,97)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem verify : walk [5,3,2,1] rows := by decide +kernel

end Cert247


def H1 : Prop :=
  ∀ n p m : ℕ, p.Prime → 0 < m → p ∣ m → p*m ∈ terms n → m ∈ terms n

def H2 : Prop :=
  ∀ n : ℕ, 71 ≤ n → ∀ x ∈ terms (3*n), Even x →
    ∀ m : ℕ, Odd m → 3 ∣ m → x < 2*m → 2*m ≤ 3*x → m ∈ terms (3*n)

def H3 : Prop :=
  ∀ n : ℕ, 71 ≤ n → ∀ x ∈ terms (3*n), Even x →
    ∀ m : ℕ, Odd m → ¬ m.Prime → ¬ 3 ∣ m →
      m ≤ 2*x → 2*x < m.minFac*m → m ∈ terms (3*n)

theorem maximal (h : H1) {n m B : ℕ} (hm : 1 < m) (ho : Odd m) (hc : ¬ m.Prime)
    (he : m ∉ terms n) (hb : m ≤ B) :
    ∃ v : ℕ, Odd v ∧ ¬ v.Prime ∧ (3 ∣ v ↔ 3 ∣ m) ∧ v ≤ B ∧
      B < v.minFac*v ∧ v ∉ terms n := by
  let S := (Finset.Icc 2 B).filter fun v =>
    Odd v ∧ ¬ v.Prime ∧ (3 ∣ v ↔ 3 ∣ m) ∧ v ∉ terms n
  have hw : S.Nonempty := ⟨m, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hm,hb⟩,ho,hc,Iff.rfl,he⟩⟩
  let v := S.max' hw
  have hv : v ∈ S := S.max'_mem hw
  obtain ⟨hv',hodd,hcomp,h3,habs⟩ := Finset.mem_filter.mp hv
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv'
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.minFac_dvd v
  have up : v < v.minFac*v := by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < v by omega)
  refine ⟨v,hodd,hcomp,h3,hu,?_,habs⟩
  by_contra! hh
  have hin : v.minFac*v ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hh⟩,?_,?_,?_,?_⟩
    · have hn : v.minFac ≠ 2 := by
        intro e
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (e ▸ hd))
      exact (hp.odd_of_ne_two hn).mul hodd
    · exact Nat.not_prime_mul hp.ne_one (by omega)
    · rw [Nat.prime_three.dvd_mul]
      exact ⟨fun t => h3.mp (t.elim (fun ha => ha.trans hd) id),fun t => Or.inr (h3.mpr t)⟩
    · exact fun hpm => habs (h n _ _ hp (by omega) hd hpm)
  exact up.not_ge (S.le_max' _ hin)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a247225_R1_H2_R1.H3 := by
  intro h h3 hrest n m _ hm ho hnp hnew hg hc
  rcases lt_or_ge n 71 with hn|hn
  · exact Cert247.sound Cert247.rows 0 Cert247.verify n (Nat.zero_le _) hn m hm ho hnew hg hc
  have hm' : 2 < m := by
    have he : m ≠ 1 := by intro e;rw [e,Nat.gcd_one_left] at hg;omega
    rw [Nat.odd_iff] at ho
    omega
  by_cases hd : 3 ∣ m
  · obtain ⟨t,rfl⟩ := hd
    refine ⟨t,1,by omega,dvd_mul_left t _,by decide,by norm_num;omega,?_⟩
    intro hx
    rw [pow_one] at hx
    obtain ⟨v,hv,_,he,hb,ht,hnot⟩ := maximal h (by omega : 1 < 3*t) ho hnp hnew le_rfl
    have h3v := he.mpr (dvd_mul_right 3 t)
    have hfac := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h3v
    have hlt := Nat.mul_le_mul_right v hfac
    exact hnot (h3 n hn (2*t) hx ⟨t,by ring⟩ v hv h3v (by omega) (by omega))
  let r := Nat.log 2 m
  have hr : 0 < r := Nat.log_pos (by decide) (by omega)
  have hb : 2^r ≤ m := Nat.pow_log_le_self _ (by omega)
  have ht : m < 2^r*2 := by rw [← pow_succ];exact Nat.lt_pow_succ_log_self (by decide) _
  have hp : Even (2^r) := even_iff_two_dvd.mpr (dvd_pow_self _ hr.ne')
  refine ⟨1,r,by decide,one_dvd _,hr,?_,?_⟩
  · rw [mul_one]
    exact lt_of_le_of_ne hb (fun e => (Nat.not_even_iff_odd.mpr ho) (e ▸ hp))
  · rw [mul_one]
    intro hx
    obtain ⟨v,hv,hc',he,hu,hl,hnv⟩ := maximal h (by omega) ho hnp hnew
      (show m ≤ 2*2^r by omega)
    exact hnv (hrest n hn _ hx hp v hv hc' (fun h => hd (he.mp h)) hu hl)

end OMA.R_oeis_a247225_R1_H2_R1_H3_R1


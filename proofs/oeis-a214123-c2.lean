import OMAStatements.S_oeis_a214123_c2
import Mathlib.Tactic

open OMA.S_oeis_a214123_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a214123_c2.main := by
  have hleast (n : Nat) : least n 1 ↔ prime (2*n-1) := by
    have he : n + 1*(n-1) = 2*n-1 := by omega
    unfold least
    rw [he]
    exact ⟨fun h => h.2.1, fun h => ⟨by omega, h, fun j hj _ => by omega⟩⟩
  have hodd (p : Nat) (hp : prime p) (hgt : 2 < p) : p % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases hp.2 2 hd with htwo | htwo <;> omega
  have hfrom (p : Nat) (hp : prime p) (hgt : 2 < p) : least ((p+1)/2) 1 := by
    have ho := hodd p hp hgt
    apply (hleast _).2
    have he : 2*((p+1)/2)-1 = p := by omega
    rwa [he]
  refine ⟨fun n _ => hleast n, hfrom, ?_⟩
  constructor
  · intro ht B
    obtain ⟨p, hgt, hp, hp'⟩ := ht (2*B+2)
    have hn : (p+1)/2 + 1 = ((p+2)+1)/2 := by omega
    refine ⟨(p+1)/2, by omega, by omega, hfrom p hp (by omega), ?_⟩
    rw [hn]
    exact hfrom (p+2) hp' (by omega)
  · intro hl B
    obtain ⟨n, hgt, hn, h, h'⟩ := hl B
    refine ⟨2*n-1, by omega, (hleast n).1 h, ?_⟩
    have he : (2*n-1)+2 = 2*(n+1)-1 := by omega
    rw [he]
    exact (hleast (n+1)).1 h'

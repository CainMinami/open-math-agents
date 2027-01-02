import OMAReductions.R_bb25_sideway_spikes_R2_H2_R1
import Mathlib.Data.List.Basic

-- Credit: @bigdegenenergy
-- Four-cell proof by @mikkolaaks0.
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- The left boundary argument is inspired by the return method of
-- @Pampasgras for Peculiar Pattern. All checks below use the Sideway
-- Spikes table. The right tape at re-entry is arbitrary.
namespace SpikeLeft
open OMA.S_bb25_sideway_spikes State Symbol

-- The allowed words in the four oldest cells, written nearest first.
def good : List Symbol → Bool
  | [s4,s0,s1,s1] | [s0,s0,s0,s1] | [s1,s0,s0,s1] | [s0,s1,s0,s1] | [s1,s1,s0,s1]
  | [s0,s0,s1,s1] | [s1,s0,s1,s1] | [s0,s1,s1,s1] | [s1,s1,s1,s1] => true
  | _ => false

-- Stop when the cut is restored. Until then the head remains strictly
-- within four cells of the left edge. A halt also closes a branch.
def visit : ℕ → Cfg → Bool
  | 0,_ => false
  | n+1,c => good c.l || decide (c.l.length < 4) && (step c).all (visit n)

def valid (c : Cfg) : Prop :=
  (∃ p w, c.l = p ++ w ∧ good w) ∨ ∃ n, c.l.length < 4 ∧ (step c).all (visit n)

lemma inside (c : Cfg) : ∀ n, visit n c → valid c
  | n+1,h => by
    simp [visit] at h
    exact h.imp (fun g => ⟨[],_,rfl,g⟩) fun h => ⟨n,h⟩

lemma reenter (q : State) (w r : List Symbol) (h : good w) :
    visit 11 ⟨q,w.tail,w.headD s0,r⟩ := by
  unfold good at h
  split at h <;> first | contradiction | cases q <;> rfl

lemma all_times : ∀ t c, run t = some c → valid c
  | 0,_,rfl => inside _ 19 rfl
  | t+1,d,e => by
    obtain ⟨⟨q,l,x,r⟩,f,g⟩ := Option.bind_eq_some_iff.mp e
    rcases all_times t _ f with ⟨p,w,h,hw⟩ | ⟨n,-,h⟩
    · obtain rfl : l = p ++ w := h
      unfold step at g
      split at g
      · contradiction
      · cases g
        exact .inl ⟨_::p,w,rfl,hw⟩
      · cases g
        cases p with
        | cons z p => exact .inl ⟨p,w,rfl,hw⟩
        | nil => exact inside _ _ (reenter _ w _ hw)
    · rw [g] at h
      exact inside d n h

end SpikeLeft

theorem OMA.solution : OMA.R_bb25_sideway_spikes_R2_H2_R1.H1 := by
  intro k hk t e
  rcases k with _|k
  · omega
  rcases SpikeLeft.all_times t _ e with ⟨p,w,h,hw⟩ | ⟨n,h,-⟩
  · rw [List.replicate_succ',List.flatten_append,List.append_assoc] at h
    unfold SpikeLeft.good at hw
    split at hw <;> first | contradiction | cases (List.append_inj' h rfl).2
  · simp at h
    omega

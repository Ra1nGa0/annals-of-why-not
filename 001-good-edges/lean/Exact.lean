import Cyclic
import Levels

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


-- Extremality = an actual labelled graph and a universal bound on all such graphs.
def Possible (n m : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (L : Net U) (label : Edge U → ℝ),
    Fintype.card U = n ∧ L.length = m ∧ Simple L ∧ Good L label

def Exact (n m : ℕ) := IsGreatest {l : ℕ | Possible n l} m

theorem lower {k m : ℕ} (h : 2^k ≤ 2*m) : Possible (2*m) (k*m) := by
  haveI : NeZero m := ⟨by have : 0 < 2^k := (by positivity); omega⟩
  have ht := (cyclic_valid h).1
  exact ⟨Vert m,inferInstance,cyclic m k,_,vert_size,cyclic_size k,ht.simple,ht.good⟩

theorem upper {k l : ℕ} (hk : 4 ≤ k) (hp : Possible (2^k+2) l) :
    l ≤ k*(2^(k-1)+1) := by
  classical
  obtain ⟨U,inst,L,label,hn,rfl,hs,hg⟩ := hp
  obtain ⟨A,ht,hl⟩ := sortedNet hs hg
  have hu := upperNet ht hk hn
  rw [hl,hn] at hu
  have he : 2^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [he] at hu; nlinarith

theorem theorem_one (k : ℕ) (hk : 4 ≤ k) :
    Exact (2^k+2) (k*(2^(k-1)+1)) := by
  constructor
  · change Possible _ _
    have he : 2^k+2 = 2*(2^(k-1)+1) := by
      have hz : 2^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [hz]; ring
    rw [he]
    apply lower
    omega
  · exact fun _ hp => upper hk hp

theorem eighteen : Exact 18 36 := theorem_one 4 (by decide)
theorem thirtyFour : Exact 34 85 := theorem_one 5 (by decide)
theorem sixtySix : Exact 66 198 := theorem_one 6 (by decide)
#print axioms theorem_one
#print axioms eighteen

end GoodEdges

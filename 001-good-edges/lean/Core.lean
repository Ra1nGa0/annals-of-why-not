import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Path

open Finset
namespace GoodEdges
variable {V : Type} [Fintype V] [DecidableEq V]
set_option autoImplicit false
set_option linter.unusedSectionVars false

structure Edge (V : Type) where
  a : V
  b : V
  ne : a ≠ b
deriving DecidableEq

abbrev Net (V : Type) := List (Edge V)
variable {A Z L : Net V} {e : Edge V}

def touches (e : Edge V) (v : V) := v = e.a ∨ v = e.b
instance (e : Edge V) (v : V) : Decidable (touches e v) := by unfold touches; infer_instance
@[simp] lemma left (e : Edge V) : touches e e.a := Or.inl rfl
@[simp] lemma right (e : Edge V) : touches e e.b := Or.inr rfl

-- Newest edge first. At z = 1 this counts routes, at z = 1/2 it transports mass.
def mat (z : ℚ) : Net V → V → V → ℚ
  | [], v, i => if v = i then 1 else 0
  | e :: A, v, i => if touches e v then z * (mat z A e.a i + mat z A e.b i)
                      else mat z A v i
abbrev cnt := @mat V _ 1
abbrev P := @mat V _ (1/2)
def Thin (A : Net V) := ∀ v i, cnt A v i ≤ 1
def S (A : Net V) (v : V) := univ.filter (fun i => 0 < cnt A v i)
def N (A : Net V) (v : V) := (S A v).card

lemma nonneg {z : ℚ} (hz : 0 ≤ z) (A : Net V) (v i : V) : 0 ≤ mat z A v i := by
  induction A generalizing v with
  | nil => simp [mat]; split <;> norm_num
  | cons e A ih =>
    rw [mat]; split
    · exact mul_nonneg hz (add_nonneg (ih _) (ih _))
    · exact ih _

lemma cp (A : Net V) (v i : V) : 0 ≤ cnt A v i := nonneg (by norm_num) A v i
lemma pp (A : Net V) (v i : V) : 0 ≤ P A v i := nonneg (by norm_num) A v i

lemma mono (e : Edge V) (A : Net V) (v i : V) : cnt A v i ≤ cnt (e :: A) v i := by
  simp only [cnt, mat, one_mul]
  split
  · rename_i h
    rcases h with rfl|rfl
    · exact le_add_of_nonneg_right (cp ..)
    · exact le_add_of_nonneg_left (cp ..)
  · exact le_rfl

lemma Thin.tail (h : Thin (e :: A)) : Thin A := fun v i => (mono e A v i).trans (h v i)
lemma Thin.suffix (h : Thin (Z ++ A)) : Thin A := by
  induction Z with
  | nil => exact h
  | cons e Z ih => exact ih h.tail

lemma cnt_one (A : Net V) (v i : V) : cnt A v i = 0 ∨ 1 ≤ cnt A v i := by
  induction A generalizing v with
  | nil => by_cases h : v=i <;> simp [cnt,mat,h]
  | cons e A ih =>
    by_cases ht : touches e v
    · rcases ih e.a with ha|ha
      · rcases ih e.b with hb|hb
        · left; simp [cnt, mat, ht, show mat 1 A e.a i = 0 from ha, show mat 1 A e.b i = 0 from hb]
        · exact Or.inr (hb.trans (by simpa only [cnt, mat, ht, right, if_true] using mono e A e.b i))
      · exact Or.inr (ha.trans (by simpa only [cnt, mat, ht, left, if_true] using mono e A e.a i))
    · simpa only [cnt, mat, if_neg ht] using ih v

@[simp] lemma memS (A : Net V) (v i : V) : i ∈ S A v ↔ 0 < cnt A v i := by simp [S]
lemma ge1 {v i : V} (h : i ∈ S A v) : 1 ≤ cnt A v i :=
  (cnt_one A v i).resolve_left (ne_of_gt ((memS ..).mp h))
lemma diag (A : Net V) (v : V) : v ∈ S A v := by
  rw [memS]; induction A with
  | nil => simp [cnt, mat]
  | cons e A ih => exact ih.trans_le (mono ..)
lemma Npos (A : Net V) (v : V) : 0 < N A v := card_pos.mpr ⟨v,diag ..⟩
@[simp] lemma Nnil (v : V) : N [] v = 1 := by
  have : S [] v = {v} := by ext i; by_cases h : v=i <;> simp [cnt,mat,h,Ne.symm,eq_comm]
  simp [N,this]

lemma disj (h : Thin (e :: A)) : Disjoint (S A e.a) (S A e.b) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have t := h e.a i
  have r : cnt A e.a i + cnt A e.b i ≤ 1 := by simpa only [cnt,mat,left,if_true,one_mul] using t
  linarith [ge1 hi, ge1 hj]

lemma Sstep {v : V} (h : touches e v) : S (e :: A) v = S A e.a ∪ S A e.b := by
  ext i
  simp only [memS,mem_union,cnt,mat,h,if_true,one_mul]
  have ha : 0 ≤ mat 1 A e.a i := cp ..
  have hb : 0 ≤ mat 1 A e.b i := cp ..
  constructor
  · intro h1; by_cases h2 : 0 < mat 1 A e.a i
    · exact Or.inl h2
    · exact Or.inr (by linarith)
  · rintro (ha'|hb') <;> linarith

lemma Nstep (ht : Thin (e :: A)) {v : V} (h : touches e v) :
    N (e :: A) v = N A e.a + N A e.b := by
  unfold N; rw [Sstep h,card_union_of_disjoint (disj ht)]

lemma Nstay (A : Net V) {v : V} (h : ¬ touches e v) : N (e :: A) v = N A v := by
  simp [N,S,cnt,mat,h]

lemma splitSum {R : Type} [AddCommMonoid R] (e : Edge V) (f : V → R) :
    ∑ v, f v = f e.a + f e.b + ∑ v ∈ (univ.erase e.a).erase e.b, f v := by
  rw [← add_sum_erase univ f (mem_univ e.a),
      ← add_sum_erase (univ.erase e.a) f (show e.b ∈ univ.erase e.a from mem_erase.mpr ⟨e.ne.symm,mem_univ _⟩),add_assoc]

lemma untouched {v : V} (h : v ∈ (univ.erase e.a).erase e.b) : ¬ touches e v := by
  simp [touches] at *; tauto

lemma adj (z : ℚ) (A Z : Net V) (e : Edge V) (i j : V) :
    ∑ v, mat z (e::A) v i * mat z Z v j = ∑ v, mat z A v i * mat z (e::Z) v j := by
  rw [splitSum e, splitSum e (fun v => mat z A v i * mat z (e::Z) v j)]
  congr 1
  · simp only [mat,left,right,if_true]; ring
  · apply sum_congr rfl; intro v hv; simp [mat,untouched hv]

lemma cut (z : ℚ) (A Z : Net V) (i j : V) :
    mat z (Z.reverse ++ A) j i = ∑ v, mat z A v i * mat z Z v j := by
  induction Z generalizing A with
  | nil => simp [mat]
  | cons e Z ih => rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,adj]

lemma trans (z : ℚ) (A : Net V) (i j : V) : mat z A.reverse j i = mat z A i j := by
  simpa [mat] using cut z [] A i j

lemma Thin.rev (h : Thin A) : Thin A.reverse := by
  intro v i; unfold cnt; rw [trans]; exact h _ _

lemma Thin.early (h : Thin (Z.reverse ++ A)) : Thin A := h.suffix
lemma Thin.late (h : Thin (Z.reverse ++ A)) : Thin Z := by
  have hh := h.rev; rw [List.reverse_append,List.reverse_reverse] at hh; exact hh.suffix

lemma prob (A : Net V) (v : V) : ∑ i, P A v i = 1 := by
  induction A generalizing v with
  | nil => simp [P,mat]
  | cons e A ih =>
    unfold P at *
    by_cases h : touches e v
    · simp only [mat,h,if_true,← mul_sum,sum_add_distrib,ih]; norm_num
    · simp only [mat,if_neg h,ih]

lemma col (A : Net V) (i : V) : ∑ v, P A v i = 1 := by
  simpa only [P,trans] using prob A.reverse i

end GoodEdges

import Core

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


-- First moment of switch depth, including decisions to stay.
def cost : Net V → V → V → ℚ
  | [], _, _ => 0
  | e::A, v, i => if touches e v then
      (cost A e.a i + cost A e.b i + P A e.a i + P A e.b i) / 2
    else cost A v i

lemma total (A : Net V) : ∑ v, ∑ i, cost A v i = 2 * A.length := by
  induction A with
  | nil => simp [cost]
  | cons e A ih =>
    rw [splitSum e] at ih
    rw [splitSum e]
    have hh : ∑ v ∈ (univ.erase e.a).erase e.b, ∑ i, cost (e::A) v i =
        ∑ v ∈ (univ.erase e.a).erase e.b, ∑ i, cost A v i := by
      apply sum_congr rfl; intro v hv; simp [cost,untouched hv]
    rw [hh]
    simp only [cost,left,right,if_true,div_eq_mul_inv,← sum_mul,sum_add_distrib,prob,List.length_cons]
    push_cast; linarith

lemma zeroMass {v i : V} (h : i ∉ S A v) : P A v i = 0 ∧ cost A v i = 0 := by
  induction A generalizing v with
  | nil => by_cases h' : v=i
           · subst i; exact (h (diag ..)).elim
           · simp [P,mat,cost,h']
  | cons e A ih =>
    by_cases ht : touches e v
    · rw [Sstep ht,mem_union,not_or] at h
      obtain ⟨l,r⟩ := ih h.1; obtain ⟨l',r'⟩ := ih h.2
      simp only [cost, P, mat,ht,if_true] at *
      rw [l,r,l',r']; norm_num
    · have hh : i ∉ S A v := by simpa only [memS,cnt,mat,if_neg ht] using h
      simpa only [P,mat,cost,if_neg ht] using ih hh

lemma depth (h : Thin A) {v i : V} (hi : i ∈ S A v) :
    ∃ d : ℕ, (2:ℚ)^d * P A v i = 1 ∧ cost A v i = d * P A v i := by
  induction A generalizing v with
  | nil =>
    by_cases hh : v=i
    · exact ⟨0, by simp [P,mat,cost,hh]⟩
    · simp [cnt,mat,hh] at hi
  | cons e A ih =>
    by_cases ht : touches e v
    · rw [Sstep ht,mem_union] at hi
      have dd := Finset.disjoint_left.mp (disj h)
      rcases hi with ha|hb
      · obtain ⟨d,hd,hc⟩ := ih h.tail ha
        obtain ⟨hz,hw⟩ := zeroMass (show i ∉ S A e.b from fun hb => dd ha hb)
        refine ⟨d+1,?_⟩
        simp only [P,mat,cost,ht,if_true,pow_succ,Nat.cast_add,Nat.cast_one] at *
        rw [hz,hw,hc]; constructor <;> linarith
      · obtain ⟨d,hd,hc⟩ := ih h.tail hb
        obtain ⟨hz,hw⟩ := zeroMass (show i ∉ S A e.a from fun ha => dd ha hb)
        refine ⟨d+1,?_⟩
        simp only [P,mat,cost,ht,if_true,pow_succ,Nat.cast_add,Nat.cast_one] at *
        rw [hz,hw,hc]; constructor <;> linarith
    · have hh : i ∈ S A v := by simpa only [memS,cnt,mat,if_neg ht] using hi
      simpa only [P,mat,cost,if_neg ht] using ih h.tail hh

lemma binom (h : ℕ) : (h:ℚ)+1 ≤ 2^h := by
  induction h with
  | zero => norm_num
  | succ h ih => rw [pow_succ]; push_cast; linarith [(show 0 ≤ (h:ℚ) by positivity)]

lemma scalar (d k : ℕ) (p : ℚ) (hp : 0 ≤ p) (hd : (2:ℚ)^d * p = 1) :
    (2:ℚ)^k * (d * p) + max (2^k * p - 1) 0 ≤ 1 + ((k:ℚ)-1) * (2^k * p) := by
  rw [← le_sub_iff_add_le',max_le_iff]
  rcases le_or_gt k d with hk|hd'
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add] at hd
    have hb := mul_le_mul_of_nonneg_right (binom t) (show 0 ≤ (2:ℚ)^k * p by positivity)
    push_cast
    constructor <;> nlinarith [show 0 ≤ (t:ℚ) * (2^k * p) by positivity]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hd'.le
    rw [pow_add]; push_cast
    have hx : (2:ℚ)^d * 2^t * p = 2^t := by rw [mul_right_comm,hd,one_mul]
    have ht : t ≥ 1 := by omega
    have ht' : (1:ℚ) ≤ t := by exact_mod_cast ht
    have h2 : (2:ℚ) ≤ 2^t := by linarith [binom t]
    by_cases he : t=1
    · subst t; norm_num; constructor <;> linarith
    · have tt : (2:ℚ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right tt (show 0 ≤ (2:ℚ)^t by positivity),congrArg (fun z : ℚ => (d:ℚ)*z) hx]

def X (M : ℕ) (A : Net V) (v i : V) := (M:ℚ)*P A v i
def D (M : ℕ) (A : Net V) (v i : V) := max (X M A v i - 1) 0
def Budget (M : ℕ) (A : Net V) := ∑ v, ∑ i, D M A v i ≤ 4

lemma energy (h : Thin A) (k : ℕ) :
    (2:ℚ)^k * (2*A.length) + (∑ v, ∑ i, D (2^k) A v i) ≤
      (Fintype.card V:ℚ)*((Fintype.card V:ℚ)+((k:ℚ)-1)*2^k) := by
  rw [← total, mul_sum, ← sum_add_distrib]
  conv_rhs => rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum; intro v _
  rw [mul_sum, ← sum_add_distrib]
  have hx : (Fintype.card V:ℚ)+((k:ℚ)-1)*2^k =
      ∑ i, (1 + ((k:ℚ)-1) * (2^k * P A v i)) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,prob]; simp
  rw [card_univ,hx]
  apply sum_le_sum; intro i _
  unfold D X; push_cast
  by_cases hi : i ∈ S A v
  · obtain ⟨d,h1,h2⟩ := depth h hi; rw [h2]; exact scalar d k _ (pp ..) h1
  · obtain ⟨h1,h2⟩ := zeroMass hi; rw [h1,h2]; norm_num

lemma budget_of_excess (h : Thin A) {k M : ℕ} (hm : M = 2^k)
    (hn : Fintype.card V = M+2) (he : k*Fintype.card V + 2 ≤ 2*A.length) : Budget M A := by
  subst M
  have hh := energy h k
  have hh' : (k:ℚ)*Fintype.card V + 2 ≤ 2*A.length := by exact_mod_cast he
  have nn : (Fintype.card V:ℚ) = (2:ℚ)^k+2 := by exact_mod_cast hn
  unfold Budget
  rw [nn] at hh hh'
  linarith [mul_le_mul_of_nonneg_left hh' (show 0 ≤ (2:ℚ)^k by positivity)]

end GoodEdges

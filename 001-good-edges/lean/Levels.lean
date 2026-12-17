import Rectangle

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


variable {M : ℕ}

lemma stepTotal (e : Edge V) (f g : V → ℕ)
    (h : g e.a + g e.b = f e.a + f e.b + 2)
    (h' : ∀ v, ¬ touches e v → g v = f v) :
    ∑ v, g v = ∑ v, f v + 2 := by
  rw [splitSum e g, splitSum e f,h]
  have he : ∑ v ∈ (univ.erase e.a).erase e.b, g v = ∑ v ∈ (univ.erase e.a).erase e.b, f v :=
    sum_congr rfl fun v hv => h' v (untouched hv)
  rw [he]; omega

-- Small case: the singleton input and output rules are consequences, not hypotheses.
lemma oneRule {b c : ℕ} (hb : 0 < b) (hc : Box 16 1 c)
    (hj : b*c ≤ 1*c + 2*b + 4) : b = 1 := by
  have : 12 ≤ c := by have := hc.lo; omega
  by_contra h; have hb2 : 2 ≤ b := by omega
  nlinarith

lemma OK.ones (h : OK 16 A (e::Z)) : N A e.a = 1 ↔ N A e.b = 1 := by
  have he : N (e::Z) e.a = N (e::Z) e.b := by
    rw [Nstep h.thin.late (left _),Nstep h.thin.late (right _)]
  have hd := disj h.shift.thin.early
  constructor
  · intro ha
    have hx := h.box e.a; have hj := h.joint hd
    rw [ha] at hx; rw [ha,← he] at hj
    exact oneRule (Npos ..) hx hj
  · intro hb
    have hx := h.box e.b; have hj := h.joint hd.symm
    rw [hb] at hx; rw [hb,he] at hj
    exact oneRule (Npos ..) hx hj

lemma OK.noThree (h : OK 16 A Z) (v : V) : N A v ≠ 3 := by
  induction A generalizing Z with
  | nil => simp
  | cons e A ih =>
    by_cases ht : touches e v
    · rw [Nstep h.thin.early ht]
      have := h.back.ones
      have ha := Npos A e.a; have hb := Npos A e.b
      omega
    · rw [Nstay _ ht]; exact ih h.back

def level (a b : ℕ) := if a≤2 then a-1 else if b≤2 then 5-b else 2

lemma rules {a b : ℕ} (h : Box 16 a b) :
    (a≤2 → 6≤b) ∧ (b≤2 → 6≤a) ∧ (a≥4 → b<8) ∧ (b≥4 → a<8) := by
  have hl := h.lo; have hh := h.hi; have hf := h.flip
  refine ⟨?_,?_,?_,?_⟩
  · intro ha; nlinarith
  · intro hb; nlinarith
  · intro ha; by_contra! hb; nlinarith
  · intro hb; by_contra! ha; nlinarith

lemma levels {a b c d : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h1 : a ≠ 3) (h2 : b ≠ 3) (h3 : c ≠ 3) (h4 : d ≠ 3)
    (h5 : a=1 ↔ b=1) (h6 : c=1 ↔ d=1)
    (hx : Box 16 a (c+d)) (hy : Box 16 b (c+d))
    (hu : Box 16 (a+b) c) (hv : Box 16 (a+b) d) :
    level (a+b) c + level (a+b) d = level a (c+d) + level b (c+d) + 2 := by
  have r1 := rules hx; have r2 := rules hy
  have r3 := rules hu; have r4 := rules hv
  by_cases h : a=1
  · have : b=1 := h5.mp h
    subst a b; simp [level]
  by_cases h' : c=1
  · have : d=1 := h6.mp h'
    have l : ¬ a≤2 := by omega
    have r : ¬ b≤2 := by omega
    have s : ¬ a+b≤2 := by omega
    subst c d; simp [level,l,r,s]
  have v1 : ¬ a+b≤2 := by omega
  have v2 : ¬ c+d≤2 := by omega
  simp only [level,if_neg v1,if_neg v2]
  split_ifs <;> omega

lemma smallTotal (h : OK 16 A Z) :
    ∑ v, level (N A v) (N Z v) = 2 * A.length := by
  induction A generalizing Z with
  | nil => simp [level]
  | cons e A ih =>
    have hu := h.back
    have hh := ih hu
    rw [List.length_cons, Nat.mul_succ,← hh]
    apply stepTotal e
    · have ha := hu.box e.a; have hb := hu.box e.b
      have hc := h.box e.a; have hd := h.box e.b
      rw [Nstep hu.thin.late (left e)] at ha
      rw [Nstep hu.thin.late (right e)] at hb
      rw [Nstep h.thin.early (left e)] at hc
      rw [Nstep h.thin.early (right e)] at hd
      simp only [Nstep hu.thin.late (left e),Nstep hu.thin.late (right e),
        Nstep h.thin.early (left e),Nstep h.thin.early (right e)]
      exact levels (Npos ..) (Npos ..) (Npos ..) (Npos ..) (hu.noThree _) (hu.noThree _)
        (h.swap.noThree _) (h.swap.noThree _) hu.ones h.swap.ones ha hb hc hd
    · intro v hv; rw [Nstay _ hv,Nstay _ hv]

lemma ratio {a b : ℕ} (h : Box M a b) (hm : 32 ≤ M) : a*b+8 < 2*M := by
  have hx := h.hi; have hy := h.flip
  by_contra! hf
  have ha : M ≤ 12+2*a := by omega
  have hb : M ≤ 12+2*b := by omega
  have ha' : 10 ≤ a := by omega
  have hb' : 10 ≤ b := by omega
  nlinarith

lemma powerEq {a b c x y : ℕ} (hm : 32 ≤ M) (ha : Box M a c) (hb : Box M b c)
    (hx : a = 2^x) (hy : b = 2^y) : x=y := by
  have h1 := ratio ha hm; have h2 := ratio hb hm
  have h3 := ha.lo; have h4 := hb.lo
  rcases lt_trichotomy x y with hh|hh|hh
  · have ht : a*2 ≤ b := by rw [hx,hy,← pow_succ]; exact Nat.pow_le_pow_right (by decide) hh
    nlinarith [Nat.mul_le_mul_right c ht]
  · exact hh
  · have ht : b*2 ≤ a := by rw [hx,hy,← pow_succ]; exact Nat.pow_le_pow_right (by decide) hh
    nlinarith [Nat.mul_le_mul_right c ht]

lemma bigTotal (h : OK M A Z) (hm : 32 ≤ M) :
    ∃ f : V → ℕ, (∀ v, N A v = 2^(f v)) ∧ ∑ v, f v = 2*A.length := by
  induction A generalizing Z with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons e A ih =>
    obtain ⟨f,hf,hs⟩ := ih h.back
    have he : N (e::Z) e.a = N (e::Z) e.b := by
      rw [Nstep h.back.thin.late (left _),Nstep h.back.thin.late (right _)]
    have hb := h.back.box e.b; rw [← he] at hb
    have hxy := powerEq hm (h.back.box e.a) hb (hf _) (hf _)
    refine ⟨fun v => if touches e v then f v + 1 else f v,?_,?_⟩
    · intro v
      dsimp only
      by_cases ht : touches e v
      · rw [Nstep h.thin.early ht,if_pos ht,hf,hf,hxy,pow_succ]
        rcases ht with rfl|rfl <;> simp [hxy,Nat.mul_two]
      · rw [Nstay _ ht,if_neg ht,hf]
    · rw [List.length_cons,Nat.mul_succ,← hs]
      apply stepTotal e
      · simp only [left,right,if_true]; omega
      · intro v hv; simp [hv]

theorem upperNet (h : Thin A) {k : ℕ} (hk : 4 ≤ k) (hn : Fintype.card V = 2^k+2) :
    2*A.length ≤ k * Fintype.card V := by
  by_contra! bad
  have he : k*Fintype.card V + 2 ≤ 2*A.length := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [hn,pow_add] at bad ⊢
    have hh : (4+t)*(2^4*2^t+2) = 2*((4+t)*(8*2^t+1)) := by ring
    omega
  have h0 : OK (2^k) A [] := ⟨h,budget_of_excess h rfl hn he,hn⟩
  rcases eq_or_lt_of_le hk with hh|hh
  · subst k
    have ht := smallTotal (show OK 16 A [] from h0)
    have hh : ∑ v, level (N A v) (N [] v) ≤ ∑ _v : V, (4:ℕ) := by
      apply sum_le_sum; intro v _; have := Npos A v; have := Npos ([] : Net V) v; unfold level; split_ifs <;> omega
    rw [ht,sum_const,card_univ,smul_eq_mul] at hh; omega
  · have hm : 32 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (i:=5) (by decide) hh
    obtain ⟨f,hf,hs⟩ := bigTotal h0 hm
    have hl : ∑ v, f v ≤ ∑ _v : V, k := by
      apply sum_le_sum; intro v _
      have hc : N A v ≤ Fintype.card V := card_le_univ _
      rw [hf,hn] at hc
      by_contra! hh'
      have hh2 := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1 ≤ f v from hh')
      rw [pow_succ] at hh2; omega
    rw [hs,sum_const,card_univ,smul_eq_mul,mul_comm _ k] at hl; omega

end GoodEdges

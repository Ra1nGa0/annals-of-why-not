import Graph

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


lemma addThin (h : Thin A) (hd : Disjoint (S A e.a) (S A e.b)) : Thin (e::A) := by
  intro v i
  by_cases hv : touches e v
  · simp only [cnt,mat,if_pos hv,one_mul]
    by_cases ha : 0 < cnt A e.a i
    · have hb : ¬ 0 < cnt A e.b i := fun hb =>
        disjoint_left.mp hd ((memS ..).mpr ha) ((memS ..).mpr hb)
      exact add_le_of_le_of_nonpos (h ..) (le_of_not_gt hb)
    · exact add_le_of_nonpos_of_le (le_of_not_gt ha) (h ..)
  · simpa only [cnt,mat,if_neg hv] using h v i

variable {m : ℕ} [NeZero m]
abbrev Vert (m : ℕ) := ZMod m × Bool

-- Reflecting the indexing of one shore turns the shifts into x + y = d.
def pairEdge (d x : ZMod m) : Edge (Vert m) :=
  ⟨(x,false),(d-x,true),by simp⟩

def layer (d : ZMod m) (xs : List (ZMod m)) := xs.map (pairEdge d)

lemma unchanged (d x : ZMod m) (xs : List (ZMod m)) (hx : x ∉ xs)
    (B : Net (Vert m)) (v : Vert m) (hv : touches (pairEdge d x) v) :
    S (layer d xs ++ B) v = S B v := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at hx
    have hh : ¬ touches (pairEdge d y) v := by
      rcases hv with rfl|rfl <;> simp [touches,pairEdge,hx.1]
    change S (pairEdge d y :: (layer d ys ++ B)) v = S B v
    rw [← ih hx.2]
    ext i
    simp only [memS,cnt,mat,if_neg hh]

def off (v i : Vert m) := if v.2=i.2 then v.1-i.1 else v.1+i.1
lemma off_sum (d x : ZMod m) (i : Vert m) :
    off (pairEdge d x).a i + off (pairEdge d x).b i = d := by
  rcases i with ⟨y,(_|_)⟩ <;> simp [off,pairEdge]

def InRange (k : ℕ) (B : Net (Vert m)) :=
  ∀ v i, i ∈ S B v → ∃ t : ℕ, t < 2^(k-1) ∧ off v i = (t : ZMod m)

lemma separated {B : Net (Vert m)} {k : ℕ} (hr : InRange k B) (h0 : k=0 → B=[])
    (hm : 2^k ≤ m) (x : ZMod m) :
    let e := pairEdge ((↑(2^k-1 : ℕ)) : ZMod m) x
    Disjoint (S B e.a) (S B e.b) := by
  intro e; apply disjoint_left.mpr; intro i ha hb
  cases k with
  | zero =>
    rw [h0 rfl] at ha hb
    have hh (v : Vert m) (h : i ∈ S [] v) : v=i := by
      by_contra hn; simp [cnt,mat,hn] at h
    exact e.ne ((hh _ ha).trans (hh _ hb).symm)
  | succ k =>
    obtain ⟨a,ha',h1⟩ := hr _ _ ha
    obtain ⟨b,hb',h2⟩ := hr _ _ hb
    have h3 : ((↑(a+b : ℕ)) : ZMod m) = ↑(2^(k+1)-1 : ℕ) := by
      rw [Nat.cast_add,← h1,← h2]; exact off_sum ..
    rw [pow_succ] at hm h3
    simp only [Nat.add_sub_cancel] at ha' hb'
    have he := congrArg ZMod.val h3
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at he
    omega

lemma reflect {k : ℕ} {v w i : Vert m} (h : off v i + off w i = ↑(2^k-1 : ℕ))
    (hs : ∃ t : ℕ, t < 2^(k-1) ∧ off w i = (t : ZMod m)) :
    ∃ t : ℕ, t < 2^k ∧ off v i = (t : ZMod m) := by
  obtain ⟨t,ht,he⟩ := hs
  have hle : t < 2^k := ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨2^k-1-t,by omega,?_⟩
  rw [Nat.cast_sub (show t ≤ 2^k-1 by omega),← he,← h,add_sub_cancel_right]

lemma grow {B : Net (Vert m)} {k : ℕ} (h : Thin B) (hr : InRange k B)
    (h0 : k=0 → B=[]) (hm : 2^k ≤ m) (xs : List (ZMod m)) (hn : xs.Nodup) :
    let C := layer ((↑(2^k-1 : ℕ)) : ZMod m) xs ++ B
    Thin C ∧ InRange (k+1) C := by
  let d := ((↑(2^k-1 : ℕ)) : ZMod m)
  induction xs with
  | nil =>
    refine ⟨h,?_⟩
    intro v i hi
    obtain ⟨t,ht,hh⟩ := hr v i hi
    exact ⟨t,ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),hh⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    obtain ⟨ht,hr'⟩ := ih hxs
    let D := layer d xs ++ B
    let e := pairEdge d x
    have ha : S D e.a = S B e.a := unchanged d x xs hx B _ (left _)
    have hb : S D e.b = S B e.b := unchanged d x xs hx B _ (right _)
    change Thin (e::D) ∧ InRange (k+1) (e::D)
    refine ⟨addThin ht (by rw [ha,hb]; exact separated hr h0 hm x),?_⟩
    intro v i hi
    by_cases hv : touches e v
    · rw [Sstep hv,ha,hb,mem_union] at hi
      rw [Nat.add_sub_cancel]
      have stay (u : Vert m) (hu : i ∈ S B u) : ∃ t : ℕ, t < 2^k ∧ off u i = ↑t := by
        obtain ⟨t,ht',he⟩ := hr u i hu
        exact ⟨t,ht'.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),he⟩
      have he : off e.a i + off e.b i = ↑(2^k-1 : ℕ) := off_sum ..
      rcases hv with rfl|rfl
      · exact hi.elim (stay _) (fun h1 => reflect he (hr _ _ h1))
      · rw [add_comm] at he
        exact hi.elim (fun h1 => reflect he (hr _ _ h1)) (stay _)
    · apply hr' v i; simpa only [memS,cnt,mat,if_neg hv] using hi

noncomputable def cyclic (m : ℕ) [NeZero m] : ℕ → Net (Vert m)
  | 0 => []
  | k+1 => layer (↑(2^k-1 : ℕ)) (univ : Finset (ZMod m)).toList ++ cyclic m k

lemma cyclic_valid {k : ℕ} (hm : 2^k ≤ 2*m) :
    Thin (cyclic m k) ∧ InRange k (cyclic m k) := by
  induction k with
  | zero =>
    rw [cyclic]
    refine ⟨fun v i => by simp only [cnt,mat]; split <;> norm_num,?_⟩
    intro v i h
    have he : v=i := by by_contra hh; simp [cnt,mat,hh] at h
    subst v; exact ⟨0,by decide,by simp [off]⟩
  | succ k ih =>
    rw [pow_succ] at hm
    obtain ⟨h,hr⟩ := ih (by omega)
    rw [cyclic]
    exact grow h hr (by rintro rfl; rfl) (by omega) _ (nodup_toList _)

lemma cyclic_size (k : ℕ) : (cyclic m k).length = k*m := by
  induction k with
  | zero => simp [cyclic]
  | succ k ih => simp [cyclic,layer,ih,ZMod.card,Nat.succ_mul,add_comm]

lemma vert_size : Fintype.card (Vert m) = 2*m := by simp [Vert,ZMod.card,mul_comm]

end GoodEdges

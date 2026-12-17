import Core

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


-- Ordered pairs store an undirected edge once. Link accepts either traversal.
def Link (e : Edge V) (x y : V) : Prop := (e.a=x ∧ e.b=y) ∨ (e.b=x ∧ e.a=y)

def Simple (L : Net V) := L.Pairwise fun e f => ¬ Link f e.a e.b

-- A simple path in traversal order. The departing vertex cannot occur later.
inductive Path : V → Net V → V → Prop where
  | stop (x : V) : Path x [] x
  | step {x y z : V} {e : Edge V} {p : Net V} (edge : Link e x y)
      (fresh : ∀ f ∈ p, ¬ touches f x) (tail : Path y p z) : Path x (e::p) z

def Good (L : Net V) (label : Edge V → ℝ) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∀ ⦃p q : Net V⦄, Path x p y → Path x q y →
    (∀ f ∈ p, f ∈ L) → (∀ f ∈ q, f ∈ L) →
    p.Pairwise (fun a b => label a ≤ label b) →
    q.Pairwise (fun a b => label a ≤ label b) → p = q

def Ordered (L : Net V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∀ ⦃p q : Net V⦄, Path x p y → Path x q y →
    p.Sublist L → q.Sublist L → p = q

variable {v w i : V} {p q : Net V}
lemma Link.hit (h : Link e v w) : touches e v ∧ touches e w := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
lemma Link.unique (h : Link e v w) (g : Link e v i) : w=i := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨ha,hb⟩|⟨ha,hb⟩ <;> first | exact hb | exact (e.ne ha).elim | exact (e.ne ha.symm).elim
lemma Link.ne (h : Link e v w) : v ≠ w := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e.ne
  · exact e.ne.symm
lemma Link.disjoint (h : Link e v w) (ht : Thin (e::A)) : Disjoint (S A v) (S A w) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact disj ht
  · exact (disj ht).symm

lemma Path.nodup (h : Path v p w) : p.Nodup := by
  induction h with
  | stop => simp
  | @step x y z e p edge fresh tail ih =>
    exact List.nodup_cons.mpr ⟨fun he => fresh e he edge.hit.1,ih⟩

lemma Path.none (h : Path v p w) (hn : v ≠ w) : ∃ f ∈ p, touches f w := by
  induction h with
  | stop => contradiction
  | @step x y z e p edge _ tail ih =>
    by_cases he : y=z
    · exact ⟨e,List.mem_cons_self, he ▸ edge.hit.2⟩
    · obtain ⟨f,hf,ht⟩ := ih he
      exact ⟨f,List.mem_cons_of_mem _ hf,ht⟩

lemma Path.initial (h : Path v p w) (ht : ∃ f ∈ p, touches f i) :
    ∃ q : Net V, q.Sublist p ∧ Path v q i := by
  induction h with
  | stop => simp at ht
  | @step x y z e p edge fresh tail ih =>
    by_cases hx : x=i
    · subst i; exact ⟨[],List.nil_sublist _,.stop _⟩
    by_cases hy : y=i
    · subst i; exact ⟨[e],(List.nil_sublist _).cons₂ _,.step edge (by simp) (.stop _)⟩
    obtain ⟨f,hf,ht⟩ := ht
    rcases List.mem_cons.mp hf with he|he
    · subst f; rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold touches at ht <;> tauto
    obtain ⟨q,hq,hw⟩ := ih ⟨f,he,ht⟩
    exact ⟨e::q,hq.cons₂ _,.step edge (fun f hf => fresh f (hq.subset hf)) hw⟩

lemma Ordered.extend (g : Ordered (e::A)) (hne : e ∉ A) (l : Link e v w)
    (hp : Path w p i) (hs : p.Sublist A) : Path v (e::p) i := by
  apply Path.step l _ hp
  intro f hf hfv
  obtain ⟨q,hq,hh⟩ := hp.initial ⟨f,hf,hfv⟩
  have l' : Link e w v := by unfold Link at *; tauto
  have heq := g l.ne.symm (Path.step l' (by simp) (.stop v)) hh
    ((List.nil_sublist A).cons₂ _) ((hq.trans hs).cons _)
  exact hne ((hq.trans hs).subset (heq ▸ List.mem_cons_self))

lemma available (g : Ordered A) (hn : A.Nodup) (hi : i ∈ S A v) :
    ∃ p : Net V, p.Sublist A ∧ Path v p i := by
  induction A generalizing v with
  | nil =>
    have : v=i := by by_contra hh; simp [cnt,mat,hh] at hi
    subst i; exact ⟨[],List.Sublist.refl _,.stop _⟩
  | cons e A ih =>
    have h0 : Ordered A := fun _ _ h _ _ hp hq sp sq => g h hp hq (sp.cons _) (sq.cons _)
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    have stay (h : i ∈ S A v) : ∃ p : Net V, p.Sublist (e::A) ∧ Path v p i := by
      obtain ⟨p,hs,hp⟩ := ih h0 hn h
      exact ⟨p,hs.cons _,hp⟩
    have move {u : V} (h : i ∈ S A u) (hl : Link e v u) :
        ∃ p : Net V, p.Sublist (e::A) ∧ Path v p i := by
      obtain ⟨p,hs,hp⟩ := ih h0 hn h
      exact ⟨e::p,hs.cons₂ _,g.extend he hl hp hs⟩
    by_cases ht : touches e v
    · rw [Sstep ht,mem_union] at hi
      rcases ht with rfl|rfl
      · exact hi.elim stay (fun hb => move hb (Or.inl ⟨rfl,rfl⟩))
      · exact hi.elim (fun ha => move ha (Or.inr ⟨rfl,rfl⟩)) stay
    · apply stay; simpa only [memS,cnt,mat,if_neg ht] using hi

lemma Ordered.thin (g : Ordered A) (hn : A.Nodup) : Thin A := by
  induction A with
  | nil => intro v i; simp only [cnt,mat]; split <;> norm_num
  | cons e A ih =>
    have h0 : Ordered A := fun _ _ h _ _ hp hq sp sq => g h hp hq (sp.cons _) (sq.cons _)
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    have ht := ih h0 hn
    intro v i
    have hno : i ∈ S A e.a → i ∈ S A e.b → False := by
      intro ha hb
      obtain ⟨p,sp,hp⟩ := available h0 hn ha
      obtain ⟨q,sq,hq⟩ := available h0 hn hb
      have hm := g.extend he (show Link e e.a e.b from Or.inl ⟨rfl,rfl⟩) hq sq
      by_cases hi : e.a=i
      · subst i
        obtain ⟨f,hf,hf'⟩ := hq.none e.ne.symm
        cases hm with
        | step _ fresh _ => exact fresh _ hf hf'
      · have heq := g hi hm hp (sq.cons₂ _) (sp.cons _)
        exact he (sp.subset (heq ▸ List.mem_cons_self))
    by_cases hv : touches e v
    · simp only [cnt,mat,if_pos hv,one_mul]
      by_cases ha : 0 < cnt A e.a i
      · have hb := mt (memS ..).mpr (hno ((memS ..).mpr ha))
        exact add_le_of_le_of_nonpos (ht ..) (le_of_not_gt hb)
      · exact add_le_of_nonpos_of_le (le_of_not_gt ha) (ht ..)
    · simpa only [cnt,mat,if_neg hv] using ht v i


lemma Simple.nodup (h : Simple A) : A.Nodup := by
  exact List.Pairwise.imp (fun {a b} hn he => hn (by subst b; exact Or.inl ⟨rfl,rfl⟩)) h

theorem sortedNet (h : Simple L) {label : Edge V → ℝ} (hg : Good L label) :
    ∃ A : Net V, Thin A ∧ A.length = L.length := by
  classical
  let r := fun a b => decide (label a ≤ label b)
  have hsort : (L.mergeSort r).Pairwise (fun a b => label a ≤ label b) := by
    have ht : ∀ a b c, r a b → r b c → r a c := by
      simp only [r,decide_eq_true_eq]; exact fun _ _ _ => le_trans
    have hu : ∀ a b, (r a b || r b a) = true := by
      simp only [r,Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _
    simpa only [r,decide_eq_true_eq] using List.sorted_mergeSort ht hu L
  have hp := List.mergeSort_perm L r
  refine ⟨_,Ordered.thin ?_ (hp.nodup_iff.mpr h.nodup),hp.length_eq⟩
  intro x y hxy p q u v sp sq
  exact hg hxy u v (fun _ hi => hp.mem_iff.mp (sp.subset hi))
    (fun _ hi => hp.mem_iff.mp (sq.subset hi)) (hsort.sublist sp) (hsort.sublist sq)

lemma reach (hp : Path v p i) (hs : p.Sublist A) : i ∈ S A v := by
  induction A generalizing p v with
  | nil =>
    have he := List.sublist_nil.mp hs
    subst p; cases hp; exact diag ..
  | cons e A ih =>
    rcases List.sublist_cons_iff.mp hs with h | ⟨r,rfl,hr⟩
    · rw [memS]; exact ((memS ..).mp (ih hp h)).trans_le (mono ..)
    · cases hp with
      | step h _ t =>
        rw [Sstep h.hit.1,mem_union]
        have hi := ih t hr
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr hi
        · exact Or.inl hi

lemma Thin.ordered (h : Thin A) : Ordered A := by
  intro x y hxy p q hp hq sp sq
  clear hxy
  induction A generalizing p q x with
  | nil => rw [List.sublist_nil.mp sp,List.sublist_nil.mp sq]
  | cons e A ih =>
    rcases List.sublist_cons_iff.mp sp with sp | ⟨p1,rfl,sp1⟩ <;>
      rcases List.sublist_cons_iff.mp sq with sq | ⟨q1,rfl,sq1⟩
    · exact ih h.tail hp hq sp sq
    · cases hq with
      | step l _ t => exact (disjoint_left.mp (l.disjoint h) (reach hp sp) (reach t sq1)).elim
    · cases hp with
      | step l _ t => exact (disjoint_left.mp (l.disjoint h) (reach hq sq) (reach t sp1)).elim
    · cases hp with
      | step l _ t =>
        cases hq with
        | step l' _ t' =>
          cases l.unique l'
          exact congrArg (e :: ·) (ih h.tail t t' sp1 sq1)

lemma Thin.simple (h : Thin A) : Simple A := by
  induction A with
  | nil => exact List.Pairwise.nil
  | cons e A ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih h.tail⟩
    intro f hf hlink
    have hs : [f].Sublist A := List.singleton_sublist.mpr hf
    have hmem := reach (Path.step hlink (by simp) (.stop e.b)) hs
    exact disjoint_left.mp (disj h) hmem (diag ..)

lemma inOrder (ha : A.Nodup) (hp : p.Nodup) (hs : ∀ e ∈ p, e ∈ A)
    (hsort : p.Pairwise (fun a b => A.idxOf a ≤ A.idxOf b)) : p.Sublist A := by
  induction A generalizing p with
  | nil => cases p with
    | nil => exact List.Sublist.refl _
    | cons a p => exact (List.not_mem_nil (hs a List.mem_cons_self)).elim
  | cons e A ih =>
    obtain ⟨he,ha⟩ := List.nodup_cons.mp ha
    have drop (q : Net V) (hn : e ∉ q) (ht : q.Nodup) (hu : ∀ f ∈ q, f ∈ e::A)
        (hv : q.Pairwise (fun a b => (e::A).idxOf a ≤ (e::A).idxOf b)) :
        q.Sublist A := by
      have hm : ∀ f ∈ q, f ≠ e := fun f hf eq => hn (eq ▸ hf)
      refine ih ha ht (fun f hf => (List.mem_cons.mp (hu f hf)).resolve_left (hm f hf)) ?_
      apply List.pairwise_iff_get.mpr
      intro i j hij
      have hc := List.pairwise_iff_get.mp hv i j hij
      have hi := hm _ (List.get_mem q i); have hj := hm _ (List.get_mem q j)
      have aux (x : Edge V) (hx : x ≠ e) : (e :: A).idxOf x = A.idxOf x + 1 := by
        simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr hx.symm]
      rw [aux _ hi,aux _ hj] at hc; exact Nat.le_of_succ_le_succ hc
    by_cases h : e ∈ p
    · cases p with
      | nil => simp at h
      | cons a p =>
        obtain ⟨hn,hpt⟩ := List.nodup_cons.mp hp
        obtain ⟨hl,hr⟩ := List.pairwise_cons.mp hsort
        have hx : a=e := by
          apply Classical.byContradiction; intro hn'
          have hz := hl e ((List.mem_cons.mp h).resolve_left (Ne.symm hn'))
          simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr (Ne.symm hn')] at hz
        subst a
        exact (drop p hn hpt (fun f hf => hs f (List.mem_cons_of_mem _ hf)) hr).cons₂ _
    · exact (drop p h hp hs hsort).cons _

theorem Thin.good (h : Thin A) : Good A (fun e => (A.idxOf e : ℝ)) := by
  intro x y hxy p q hp hq sp sq tp tq
  apply h.ordered hxy hp hq
  · exact inOrder h.simple.nodup hp.nodup sp (by simpa using tp)
  · exact inOrder h.simple.nodup hq.nodup sq (by simpa using tq)

end GoodEdges

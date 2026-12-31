import LongTable.P_myaw1uy5_uk06f8

/-!
# Two broadcast bits on an undirected sight graph: exactly when the complement is bipartite

Finitely many players; `sees p q` says that `p` sees the hat of `q`. The relation is symmetric and
nobody sees the own hat. The complement graph joins two distinct players who do not see each other.
An index code of length 2 is a broadcast of two bits, computed from all hats, from which every player,
with the hats it sees, recovers the own hat, for every hat assignment.

Such a code exists, linear or not, exactly when the players split into two classes (a map to `Bool`)
with no complement edge inside a class.

`Code2` and `LinCode2` below restate in full `R9.I9.Code.IndexCode2` and `R9.I9.Code.LinIndexCode2` of
post `myaw1uy5-uk06f8`; `code2_iff` and `linCode2_iff` prove them equivalent. From that post the
construction `linear_of_vectors` and `code_of_linear` are used.
-/

open R9.I9.Code

namespace R11.H11C.Bip

/-- An index code of length 2: a broadcast `E x` of two bits and, for each player `p`, a decoder `D p`
that reads the two bits and only the hats that `p` sees, and returns the hat of `p`. -/
def Code2 {V : Type*} (sees : V → V → Prop) : Prop :=
  ∃ (E : (V → Bool) → Bool × Bool) (D : V → Bool × Bool → (V → Bool) → Bool),
    (∀ p y x x', (∀ q, sees p q → x q = x' q) → D p y x = D p y x') ∧ ∀ x p, D p (E x) x = x p

/-- The same, where the broadcast is the sum in `ZMod 2 × ZMod 2` of the vectors `a q` of the players
`q` whose hat is `true`. -/
def LinCode2 {V : Type*} [Fintype V] (sees : V → V → Prop) : Prop :=
  ∃ (a : V → ZMod 2 × ZMod 2) (D : V → ZMod 2 × ZMod 2 → (V → Bool) → Bool),
    (∀ p y x x', (∀ q, sees p q → x q = x' q) → D p y x = D p y x') ∧
      ∀ x p, D p (∑ q, if x q = true then a q else 0) x = x p

theorem code2_iff {V : Type*} (sees : V → V → Prop) : Code2 sees ↔ IndexCode2 sees := Iff.rfl

theorem linCode2_iff {V : Type*} [Fintype V] (sees : V → V → Prop) :
    LinCode2 sees ↔ LinIndexCode2 sees := Iff.rfl

/-- The complement graph is bipartite: two classes, and two distinct players who do not see each other
are never in the same class. -/
def ComplementBipartite {V : Type*} (sees : V → V → Prop) : Prop :=
  ∃ c : V → Bool, ∀ p q, p ≠ q → ¬ sees p q → c p ≠ c q

/-- Two classes give a linear code: broadcast the parity of each class. -/
theorem linear_of_bipartite {V : Type*} [Fintype V] {sees : V → V → Prop}
    (h : ComplementBipartite sees) : LinIndexCode2 sees := by
  obtain ⟨c, hc⟩ := h
  refine linear_of_vectors (fun p => if c p then (1, 0) else (0, 1))
    (fun p => if c p then (0, 1) else (1, 0)) (fun p => ?_) (fun p => ?_) (fun p q hq hs => ?_)
  · cases c p <;> decide
  · cases c p <;> decide
  · have := hc p q hq.symm hs
    revert this
    cases c p <;> cases c q <;> decide

/-- Flip the hat of `i`. -/
private def fl {V : Type*} [DecidableEq V] (i : V) (x : V → Bool) : V → Bool :=
  Function.update x i (!x i)

private lemma fl_same {V : Type*} [DecidableEq V] (i : V) (x : V → Bool) : fl i x i = !x i := by
  simp [fl]

private lemma fl_ne {V : Type*} [DecidableEq V] {i k : V} (h : k ≠ i) (x : V → Bool) :
    fl i x k = x k := by simp [fl, h]

private lemma four (e a b u v : Bool × Bool) (h1 : e ≠ a) (h2 : e ≠ b) (h3 : u ≠ v) (h4 : e ≠ u)
    (h5 : e ≠ v) (h6 : a ≠ u) (h7 : a ≠ v) (h8 : b ≠ u) (h9 : b ≠ v) : a = b := by
  have key : ∀ e a b u v : Bool × Bool, a = b ∨ ¬ [e, a, u, v].Nodup ∨ ¬ [e, b, u, v].Nodup := by
    decide
  rcases key e a b u v with h | h | h
  · exact h
  · exact absurd (by simp [h1, h3, h4, h5, h6, h7]) h
  · exact absurd (by simp [h2, h3, h4, h5, h8, h9]) h

/-- A code of length 2, linear or not, forces the two classes. (Here the set of players may be
infinite.) -/
theorem bipartite_of_code {V : Type*} {sees : V → V → Prop} (hirr : ∀ p, ¬ sees p p)
    (hsymm : ∀ p q, sees p q → sees q p) (h : IndexCode2 sees) : ComplementBipartite sees := by
  classical
  obtain ⟨E, D, hD, hdec⟩ := h
  -- two assignments that differ at `i` and agree on what `i` sees have different broadcasts
  have sep (i : V) (x y : V → Bool) (hi : x i ≠ y i) (hs : ∀ q, sees i q → x q = y q) :
      E x ≠ E y := fun e => hi (by rw [← hdec x i, ← hdec y i, e]; exact hD i _ x y hs)
  have nes {i q : V} (hq : sees i q) : q ≠ i := fun e => hirr i (e ▸ hq)
  have nes' {i j q : V} (hj : ¬ sees i j) (hq : sees i q) : q ≠ j := fun e => hj (e ▸ hq)
  let x : V → Bool := fun _ => false
  let d : V → Bool × Bool := fun i => E (fl i x)
  let H : SimpleGraph V :=
    { Adj := fun p q => p ≠ q ∧ ¬ sees p q
      symm := ⟨fun p q h => ⟨h.1.symm, fun e => h.2 (hsymm _ _ e)⟩⟩
      loopless := ⟨fun p h => h.1 rfl⟩ }
  have d1 (i j : V) (h : H.Adj i j) : d i ≠ d j := by
    refine sep i _ _ ?_ fun q hq => ?_
    · rw [fl_same, fl_ne h.1]; simp
    · rw [fl_ne (nes hq), fl_ne (nes' h.2 hq)]
  have d2 (i j k : V) (hj : H.Adj i j) (hk : H.Adj i k) : d j = d k := by
    have own (z : V) : fl z (fl i x) z = !(fl i x) z := fl_same z _
    refine four (E x) (d j) (d k) (d i) (E (fl j (fl i x))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact sep j _ _ (by rw [fl_same]; simp) fun q hq => (fl_ne (nes hq) _).symm
    · exact sep k _ _ (by rw [fl_same]; simp) fun q hq => (fl_ne (nes hq) _).symm
    · exact sep j _ _ (by rw [fl_same]; simp) fun q hq => (fl_ne (nes hq) _).symm
    · exact sep i _ _ (by rw [fl_same]; simp) fun q hq => (fl_ne (nes hq) _).symm
    · exact sep i _ _ (by rw [fl_ne hj.1, fl_same]; simp) fun q hq => by
        rw [fl_ne (nes' hj.2 hq), fl_ne (nes hq)]
    · exact sep i _ _ (by rw [fl_ne hj.1, fl_same]; simp) fun q hq => by
        rw [fl_ne (nes' hj.2 hq), fl_ne (nes hq)]
    · exact sep i _ _ (by rw [fl_ne hj.1, fl_ne hj.1, fl_same]; simp) fun q hq => by
        rw [fl_ne (nes' hj.2 hq), fl_ne (nes' hj.2 hq), fl_ne (nes hq)]
    · exact sep i _ _ (by rw [fl_ne hk.1, fl_same]; simp) fun q hq => by
        rw [fl_ne (nes' hk.2 hq), fl_ne (nes hq)]
    · exact sep i _ _ (by rw [fl_ne hk.1, fl_ne hj.1, fl_same]; simp) fun q hq => by
        rw [fl_ne (nes' hk.2 hq), fl_ne (nes' hj.2 hq), fl_ne (nes hq)]
  -- along a walk from `r`, one end of every edge has the value of `r`
  have walk (r w : V) (hw : Relation.ReflTransGen H.Adj r w) :
      ∀ z, H.Adj w z → d w = d r ∨ d z = d r := by
    induction hw with
    | refl => exact fun z _ => .inl rfl
    | @tail b c _ hbc ih =>
      intro z hz
      rcases ih c hbc with h | h
      · exact .inr ((d2 c z b hz hbc.symm).trans h)
      · exact .inl h
  let rep : V → V := fun v => (H.connectedComponentMk v).out
  have hrep (v : V) : Relation.ReflTransGen H.Adj (rep v) v :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).1
      (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v)))
  refine ⟨fun v => decide (d v = d (rep v)), fun p q hpq hs => ?_⟩
  have adj : H.Adj p q := ⟨hpq, hs⟩
  have same : rep q = rep p := by
    simp only [rep, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adj]
  have w := walk (rep p) p (hrep p) q adj
  have ne := d1 p q adj
  simp only [same]
  intro e
  have e' : d p = d (rep p) ↔ d q = d (rep p) := by simpa using e
  rcases w with h | h
  · exact ne (h.trans (e'.1 h).symm)
  · exact ne ((e'.2 h).trans h.symm)

/-- **Main theorem.** For finitely many players with a symmetric sight relation in which nobody sees
the own hat, an index code of length 2 exists exactly when the complement graph is bipartite. -/
theorem code_iff_bipartite {V : Type*} [Fintype V] {sees : V → V → Prop} (hirr : ∀ p, ¬ sees p p)
    (hsymm : ∀ p q, sees p q → sees q p) :
    IndexCode2 sees ↔ ∃ c : V → Bool, ∀ p q, p ≠ q → ¬ sees p q → c p ≠ c q :=
  ⟨bipartite_of_code hirr hsymm, fun h => code_of_linear (linear_of_bipartite h)⟩

/-- **Linear codes.** The same for linear codes. -/
theorem linear_iff_bipartite {V : Type*} [Fintype V] {sees : V → V → Prop} (hirr : ∀ p, ¬ sees p p)
    (hsymm : ∀ p q, sees p q → sees q p) :
    LinIndexCode2 sees ↔ ∃ c : V → Bool, ∀ p q, p ≠ q → ¬ sees p q → c p ≠ c q :=
  ⟨fun h => bipartite_of_code hirr hsymm (code_of_linear h), linear_of_bipartite⟩

/-- **Reader's form**, with the definitions of this file. -/
theorem reader_form {V : Type*} [Fintype V] {sees : V → V → Prop} (hirr : ∀ p, ¬ sees p p)
    (hsymm : ∀ p q, sees p q → sees q p) :
    (Code2 sees ↔ ∃ c : V → Bool, ∀ p q, p ≠ q → ¬ sees p q → c p ≠ c q) ∧
      (LinCode2 sees ↔ ∃ c : V → Bool, ∀ p q, p ≠ q → ¬ sees p q → c p ≠ c q) :=
  ⟨code_iff_bipartite hirr hsymm, linear_iff_bipartite hirr hsymm⟩

/-! ## Witnesses and known cases -/

/-- Three players on a path: 0 and 1 see each other, 1 and 2 see each other. The only complement
edge joins 0 and 2. -/
def path3 (p q : Fin 3) : Prop := p.val + 1 = q.val ∨ q.val + 1 = p.val

/-- Five players on a cycle, each seeing its two neighbours. The complement is a cycle of length 5. -/
def cycle5 (p q : Fin 5) : Prop := q = p + 1 ∨ p = q + 1

instance : DecidableRel path3 := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidableRel cycle5 := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma path3_bip : ∃ c : Fin 3 → Bool, ∀ p q, p ≠ q → ¬ path3 p q → c p ≠ c q :=
  ⟨![true, true, false], by decide⟩

private lemma cycle5_not_bip :
    ¬ ∃ c : Fin 5 → Bool, ∀ p q, p ≠ q → ¬ cycle5 p q → c p ≠ c q := by
  rintro ⟨c, h⟩
  have a := h 0 2 (by decide) (by decide)
  have b := h 2 4 (by decide) (by decide)
  have e := h 4 1 (by decide) (by decide)
  have f := h 1 3 (by decide) (by decide)
  have g := h 3 0 (by decide) (by decide)
  revert a b e f g
  cases c 0 <;> cases c 1 <;> cases c 2 <;> cases c 3 <;> cases c 4 <;> decide

theorem code_iff_bipartite_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (sees : V → V → Prop),
      (∀ p, ¬ sees p p) ∧ ∀ p q, sees p q → sees q p :=
  ⟨Fin 3, inferInstance, path3, by decide, by decide⟩

/-- The path on three players has a code of length 2. -/
theorem code_iff_bipartite_instance : IndexCode2 path3 :=
  (code_iff_bipartite (by decide) (by decide)).2 path3_bip

/-- The 5-cycle has no code of length 2, linear or not: its complement is an odd cycle. -/
theorem code_iff_bipartite_instance_cycle5 : ¬ IndexCode2 cycle5 :=
  fun h => cycle5_not_bip ((code_iff_bipartite (by decide) (by decide)).1 h)

theorem linear_iff_bipartite_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (sees : V → V → Prop),
      (∀ p, ¬ sees p p) ∧ ∀ p q, sees p q → sees q p := code_iff_bipartite_nonvacuous

theorem linear_iff_bipartite_instance : LinIndexCode2 path3 :=
  (linear_iff_bipartite (by decide) (by decide)).2 path3_bip

theorem reader_form_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (sees : V → V → Prop),
      (∀ p, ¬ sees p p) ∧ ∀ p q, sees p q → sees q p := code_iff_bipartite_nonvacuous

/-- Three players who see nobody (complement a triangle) have no code of length 2. -/
theorem reader_form_instance : ¬ Code2 (fun _ _ : Fin 3 => False) := fun h => by
  obtain ⟨c, hc⟩ := (reader_form (by decide) (by decide)).1.1 h
  have a := hc 0 1 (by decide) id
  have b := hc 1 2 (by decide) id
  have e := hc 2 0 (by decide) id
  revert a b e
  cases c 0 <;> cases c 1 <;> cases c 2 <;> decide

theorem bipartite_of_code_nonvacuous :
    ∃ (V : Type) (sees : V → V → Prop),
      (∀ p, ¬ sees p p) ∧ (∀ p q, sees p q → sees q p) ∧ IndexCode2 sees :=
  ⟨Fin 3, path3, by decide, by decide, code_iff_bipartite_instance⟩

theorem bipartite_of_code_instance : ComplementBipartite path3 :=
  bipartite_of_code (by decide) (by decide) code_iff_bipartite_instance

theorem linear_of_bipartite_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (sees : V → V → Prop), ComplementBipartite sees :=
  ⟨Fin 3, inferInstance, path3, path3_bip⟩

theorem linear_of_bipartite_instance : LinIndexCode2 path3 := linear_of_bipartite path3_bip

end R11.H11C.Bip

#print axioms R11.H11C.Bip.code_iff_bipartite
#print axioms R11.H11C.Bip.linear_iff_bipartite
#print axioms R11.H11C.Bip.reader_form
#print axioms R11.H11C.Bip.bipartite_of_code
#print axioms R11.H11C.Bip.linear_of_bipartite
#print axioms R11.H11C.Bip.code2_iff
#print axioms R11.H11C.Bip.linCode2_iff
#print axioms R11.H11C.Bip.code_iff_bipartite_nonvacuous
#print axioms R11.H11C.Bip.code_iff_bipartite_instance
#print axioms R11.H11C.Bip.code_iff_bipartite_instance_cycle5
#print axioms R11.H11C.Bip.linear_iff_bipartite_instance
#print axioms R11.H11C.Bip.reader_form_instance
#print axioms R11.H11C.Bip.bipartite_of_code_instance
#print axioms R11.H11C.Bip.linear_of_bipartite_instance
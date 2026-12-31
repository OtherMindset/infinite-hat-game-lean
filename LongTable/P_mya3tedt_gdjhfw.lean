import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# For which sight relations does every no-signalling model extend to a full box?

Finitely many players `V`, one two-coloured hat each; `sees j i` says that `j` sees the hat of
`i`. A *no-signalling model* gives a law of the joint guess for every colouring. A *full box*
gives a law of the joint guess for every family of reports, one report per player, which need not
agree with each other. The model *extends* if some full box returns it on agreeing reports.

Result: every model extends exactly when the sets of seen hats are pairwise disjoint, or have a
common core `C` of the shape `Cored`; equivalently when neither of two three-player patterns
`ObsA`, `ObsB` occurs. This first of three files has the definitions, the two obstructions and the
disjoint case; the equivalence is finished in the third. Finite sums only; only Mathlib.
-/

set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace R6.H6L.Extend

universe u
variable {V : Type u} [Fintype V] (sees : V → V → Prop)

/-- The chance, under the weights `p`, that the guesses of the players in `F` are those of `g`. -/
noncomputable def marg (F : Finset V) (p : (V → Bool) → ℝ) (g : V → Bool) : ℝ :=
  ∑ h ∈ univ.filter (fun h : V → Bool => ∀ j ∈ F, h j = g j), p h

/-- `p` is a probability distribution of joint guesses. -/
def IsLaw (p : (V → Bool) → ℝ) : Prop := (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1

/-- A no-signalling model on true colourings. -/
def NoSig (κ : (V → Bool) → (V → Bool) → ℝ) : Prop :=
  (∀ x, IsLaw (κ x)) ∧ ∀ (F : Finset V) (x y : V → Bool),
    (∀ j ∈ F, ∀ i, sees j i → x i = y i) → ∀ g, marg F (κ x) g = marg F (κ y) g

/-- A full box: `y j i` is the colour of hat `i` reported to player `j`. -/
def FullBox (P : (V → V → Bool) → (V → Bool) → ℝ) : Prop :=
  (∀ y, IsLaw (P y)) ∧ ∀ (F : Finset V) (y y' : V → V → Bool),
    (∀ j ∈ F, ∀ i, sees j i → y j i = y' j i) → ∀ g, marg F (P y) g = marg F (P y') g

/-- Every no-signalling model is the restriction of a full box to agreeing reports. -/
def Extendable : Prop :=
  ∀ κ, NoSig sees κ → ∃ P, FullBox sees P ∧ ∀ x g, P (fun _ => x) g = κ x g

/-- Two players share a hat that a third does not see, and the third sees a hat neither sees. -/
def ObsA : Prop := ∃ i j k p q, i ≠ j ∧ sees i p ∧ sees j p ∧ ¬ sees k p ∧
  sees k q ∧ ¬ sees i q ∧ ¬ sees j q

/-- One player `z` sees a hat of `a` that `b` misses and a hat of `b` that `a` misses. -/
def ObsB : Prop := ∃ z a b p q, sees z p ∧ sees a p ∧ ¬ sees b p ∧
  sees z q ∧ sees b q ∧ ¬ sees a q

/-- No hat is seen by two players. -/
def Apart : Prop := ∀ j k, j ≠ k → ∀ i, sees j i → ¬ sees k i

/-- There is a set `C` of hats such that each player sees only hats in `C` or sees all of `C`;
the players of the first kind see nested sets; two other players share no hat outside `C`. -/
def Cored : Prop := ∃ C : V → Prop,
  (∀ k, (∀ i, sees k i → C i) ∨ (∀ i, C i → sees k i)) ∧
  (∀ k l, (∀ i, sees k i → C i) → (∀ i, sees l i → C i) →
    (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i)) ∧
  (∀ k l, k ≠ l → ¬ (∀ i, sees k i → C i) → ¬ (∀ i, sees l i → C i) →
    ∀ i, sees k i → sees l i → C i)

/-! ## Marginals -/

lemma marg_univ (p : (V → Bool) → ℝ) (g : V → Bool) : marg univ p g = p g := by
  have : univ.filter (fun h : V → Bool => ∀ j ∈ (univ : Finset V), h j = g j) = {g} := by
    ext h; simp [funext_iff]
  rw [marg, this, sum_singleton]

lemma marg_empty (p : (V → Bool) → ℝ) (g : V → Bool) : marg ∅ p g = ∑ h, p h := by
  unfold marg; congr 1; ext h; simp

lemma marg_congr {F : Finset V} (p : (V → Bool) → ℝ) {g g' : V → Bool}
    (h : ∀ j ∈ F, g j = g' j) : marg F p g = marg F p g' := by
  unfold marg
  refine sum_congr (filter_congr fun k _ => ?_) fun _ _ => rfl
  exact forall₂_congr fun j hj => by rw [h j hj]

lemma marg_eq_ite (F : Finset V) (p : (V → Bool) → ℝ) (g : V → Bool) :
    marg F p g = ∑ h, if ∀ j ∈ F, h j = g j then p h else 0 := by
  rw [marg, sum_filter]

lemma marg_nonneg {F : Finset V} {p : (V → Bool) → ℝ} (h : ∀ g, 0 ≤ p g) (g) :
    0 ≤ marg F p g := sum_nonneg fun _ _ => h _

lemma le_marg {F : Finset V} {p : (V → Bool) → ℝ} (h : ∀ g, 0 ≤ p g) (g) : p g ≤ marg F p g :=
  single_le_sum (fun k _ => h k) (by simp)

lemma marg_split {F : Finset V} {a : V} (ha : a ∉ F) (p : (V → Bool) → ℝ) (g : V → Bool) :
    ∑ b : Bool, marg (insert a F) p (Function.update g a b) = marg F p g := by
  have e : ∀ h : V → Bool, ∀ b : Bool,
      (∀ j ∈ insert a F, h j = Function.update g a b j) ↔ (∀ j ∈ F, h j = g j) ∧ h a = b := by
    intro h b
    rw [forall_mem_insert, Function.update_self, and_comm]
    refine and_congr_left' (forall₂_congr fun j hj => ?_)
    rw [Function.update_of_ne (fun e : j = a => ha (e ▸ hj))]
  simp only [marg_eq_ite, e]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_bool]
  by_cases hF : ∀ j ∈ F, h j = g j <;> cases h a <;> simp [hF]

/-! ## The two obstructions -/

section Obstruction

variable (A B : Finset V) (p q : V)

/-- Players in `A` output the coin `c`, players in `B` output `c` flipped when `t`. -/
noncomputable def out (c t : Bool) : V → Bool :=
  fun m => if m ∈ A then c else if m ∈ B then xor c t else false

noncomputable def oκ (x g : V → Bool) : ℝ :=
  ∑ c : Bool, if g = out A B c (x p && x q) then 1 / 2 else 0

lemma oκ_marg (F : Finset V) (x g : V → Bool) :
    marg F (oκ A B p q x) g
      = ∑ c : Bool, if ∀ j ∈ F, out A B c (x p && x q) j = g j then (1/2 : ℝ) else 0 := by
  unfold marg oκ
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_ite_eq']
  simp

lemma oκ_noSig (hAB : Disjoint A B)
    (hs : ∀ a ∈ A, ∀ b ∈ B, (sees a p ∨ sees b p) ∧ (sees a q ∨ sees b q)) :
    NoSig sees (oκ A B p q) := by
  refine ⟨fun x => ⟨fun g => sum_nonneg fun c _ => by split_ifs <;> norm_num, ?_⟩, ?_⟩
  · have h := oκ_marg A B p q ∅ x (fun _ => false)
    rw [marg_empty] at h
    rw [h]; simp
  intro F x y hxy g
  rw [oκ_marg, oκ_marg]
  by_cases hA : ∃ a ∈ F, a ∈ A
  · by_cases hB : ∃ b ∈ F, b ∈ B
    · obtain ⟨a, haF, ha⟩ := hA
      obtain ⟨b, hbF, hb⟩ := hB
      have e : ∀ r, (sees a r ∨ sees b r) → x r = y r := fun r h =>
        h.elim (hxy a haF r) (hxy b hbF r)
      rw [e p (hs a ha b hb).1, e q (hs a ha b hb).2]
    · have : ∀ c t t', ∀ j ∈ F, out A B c t j = out A B c t' j := by
        intro c t t' j hj
        have : j ∉ B := fun h => hB ⟨j, hj, h⟩
        simp [out, this]
      refine sum_congr rfl fun c _ => ?_
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [this c _ (y p && y q) j hj])
  · have : ∀ c t, ∀ j ∈ F, out A B c t j = out A B (xor c t) false j := by
      intro c t j hj
      have : j ∉ A := fun h => hA ⟨j, hj, h⟩
      simp [out, this]
    have key : ∀ t : Bool,
        (∑ c : Bool, if ∀ j ∈ F, out A B c t j = g j then (1/2 : ℝ) else 0)
          = ∑ c : Bool, if ∀ j ∈ F, out A B c false j = g j then (1/2 : ℝ) else 0 := by
      intro t
      have e : ∀ c : Bool, (∀ j ∈ F, out A B c t j = g j) =
          (∀ j ∈ F, out A B (xor c t) false j = g j) := fun c =>
        propext (forall₂_congr fun j hj => by rw [this c t j hj])
      simp only [e]
      cases t <;> simp [add_comm]
    rw [key, key (y p && y q)]

/-- Surely under the weights `w`: every outcome of positive weight has the property. -/
def Sure (w : (V → Bool) → ℝ) (E : (V → Bool) → Prop) : Prop := ∀ g, w g ≠ 0 → E g

lemma Sure.transfer {w w' : (V → Bool) → ℝ} (hw : ∀ g, 0 ≤ w g) (hw' : ∀ g, 0 ≤ w' g)
    {F : Finset V} (h : ∀ g, marg F w g = marg F w' g) {E : (V → Bool) → Prop}
    (hE : ∀ g g', (∀ j ∈ F, g j = g' j) → E g → E g') (s : Sure w E) : Sure w' E := by
  intro g hg
  have h1 : 0 < marg F w g := by
    rw [h]; exact lt_of_lt_of_le (lt_of_le_of_ne (hw' g) (Ne.symm hg)) (le_marg hw' g)
  obtain ⟨k, hk, hk0⟩ := exists_ne_zero_of_sum_ne_zero h1.ne'
  exact hE k g (mem_filter.1 hk).2 (s k hk0)

lemma pair_fact {P : (V → V → Bool) → (V → Bool) → ℝ} (hP : FullBox sees P)
    (hext : ∀ x g, P (fun _ => x) g = oκ A B p q x g) {m n : V} (hm : m ∈ A) (hn : n ∈ A ∨ n ∈ B)
    (hAB : Disjoint A B) (x : V → Bool) (y : V → V → Bool)
    (hym : ∀ i, sees m i → y m i = x i) (hyn : ∀ i, sees n i → y n i = x i) :
    Sure (P y) fun g => xor (g m) (g n) = (decide (n ∈ B) && (x p && x q)) := by
  have s : Sure (P fun _ => x) fun g => xor (g m) (g n) = (decide (n ∈ B) && (x p && x q)) := by
    intro g hg
    rw [hext] at hg
    obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero hg
    split_ifs at hc with h
    · subst h
      rcases hn with hn | hn
      · have : n ∉ B := disjoint_left.1 hAB hn
        simp [out, hm, hn, this]
      · have : n ∉ A := disjoint_right.1 hAB hn
        simp only [out, hm, hn, this, ite_true, ite_false, decide_true, Bool.true_and]
        cases c <;> simp
    · exact absurd rfl hc
  refine s.transfer (hP.1 _).1 (hP.1 _).1 (F := {m, n}) (hP.2 _ _ _ ?_) ?_
  · intro j hj i hi
    rcases mem_insert.1 hj with rfl | hj
    · exact (hym i hi).symm
    · rw [mem_singleton.1 hj] at hi ⊢; exact (hyn i hi).symm
  · intro g g' h e
    rwa [← h m (by simp), ← h n (by simp)]

end Obstruction

lemma exists_outcome {w : (V → Bool) → ℝ} (h : IsLaw w) : ∃ g, w g ≠ 0 := by
  by_contra hc
  push Not at hc
  have := h.2
  simp [hc] at this

/-- The colouring with hat `p` of colour `v`, hat `q` of colour `w`, all others `false`. -/
noncomputable def two (p q : V) (v w : Bool) : V → Bool :=
  fun m => if m = p then v else if m = q then w else false

theorem not_extendable_of_obsA (h : ObsA sees) : ¬ Extendable sees := by
  obtain ⟨i, j, k, p, q, hij, hip, hjp, hkp, hkq, hiq, hjq⟩ := h
  intro he
  have hki : k ≠ i := fun e => hkp (e ▸ hip)
  have hkj : k ≠ j := fun e => hkp (e ▸ hjp)
  have hpq : q ≠ p := fun e => hkp (e ▸ hkq)
  have hAB : Disjoint ({k} : Finset V) {i, j} := by simp [hki, hkj]
  obtain ⟨P, hP, hext⟩ := he _ (oκ_noSig sees {k} {i, j} p q hAB (by
    intro a ha b hb
    rw [mem_singleton.1 ha]
    rcases mem_insert.1 hb with rfl | hb
    · exact ⟨Or.inr hip, Or.inl hkq⟩
    · rw [mem_singleton.1 hb]; exact ⟨Or.inr hjp, Or.inl hkq⟩))
  have P1 : two p q true true p = true := by simp [two]
  have agP : ∀ (m : V), ¬ sees m p → ∀ (v v' w : Bool), ∀ r, sees m r →
      two p q v w r = two p q v' w r := by
    intro m hm v v' w r hr
    have : r ≠ p := fun e => hm (e ▸ hr)
    simp [two, this]
  have agQ : ∀ (m : V), ¬ sees m q → ∀ (v w w' : Bool), ∀ r, sees m r →
      two p q v w r = two p q v w' r := by
    intro m hm v w w' r hr
    have : r ≠ q := fun e => hm (e ▸ hr)
    by_cases h : r = p <;> simp [two, this, h]
  set y : V → V → Bool := fun m => if m = j then two p q false true else two p q true true with hy
  set y' : V → V → Bool := fun m => if m = k then two p q false false else y m with hy'
  have yk : y k = two p q true true := by simp [hy, hkj]
  have yi : y i = two p q true true := by simp [hy, hij]
  have yj : y j = two p q false true := by simp [hy]
  have y'k : y' k = two p q false false := by simp [hy']
  have y'i : y' i = y i := by simp [hy', hki.symm]
  have y'j : y' j = y j := by simp [hy', hkj.symm]
  have pf := fun (n : V) (hn : n ∈ ({i, j} : Finset V)) =>
    pair_fact sees {k} {i, j} p q hP hext (m := k) (n := n) (mem_singleton_self k) (Or.inr hn) hAB
  have a1 := pf i (by simp) (two p q true true) y (by simp [yk]) (by simp [yi])
  have a2 := pf j (by simp) (two p q false true) y
    (fun r hr => by rw [yk]; exact agP k hkp _ _ _ r hr) (by simp [yj])
  have diff : Sure (P y) fun g => g i ≠ g j := by
    intro g hg e
    have h1 := a1 g hg
    have h2 := a2 g hg
    cases hk : g k <;> cases hj : g j <;> simp [two, hpq, e, hk, hj] at h1 h2
  have diff' : Sure (P y') fun g => g i ≠ g j := by
    refine diff.transfer (hP.1 _).1 (hP.1 _).1 (F := {i, j}) (hP.2 _ _ _ ?_) ?_
    · intro m hm r _
      rcases mem_insert.1 hm with rfl | hm
      · rw [y'i]
      · rw [mem_singleton.1 hm, y'j]
    · intro g g' h e
      rwa [← h i (by simp), ← h j (by simp)]
  have b1 := pf i (by simp) (two p q true false) y'
    (fun r hr => by rw [y'k]; exact agP k hkp _ _ _ r hr)
    (fun r hr => by rw [y'i, yi]; exact agQ i hiq _ _ _ r hr)
  have b2 := pf j (by simp) (two p q false false) y' (by simp [y'k])
    (fun r hr => by rw [y'j, yj]; exact agQ j hjq _ _ _ r hr)
  obtain ⟨g, hg⟩ := exists_outcome (hP.1 y')
  have h1 := b1 g hg
  have h2 := b2 g hg
  simp [two, hpq] at h1 h2
  exact diff' g hg (by rw [← h1, ← h2])

theorem not_extendable_of_obsB (h : ObsB sees) : ¬ Extendable sees := by
  obtain ⟨z, a, b, p, q, hzp, hap, hbp, hzq, hbq, haq⟩ := h
  intro he
  have hza : z ≠ a := fun e => haq (e ▸ hzq)
  have hzb : z ≠ b := fun e => hbp (e ▸ hzp)
  have hab : a ≠ b := fun e => hbp (e ▸ hap)
  have hpq : q ≠ p := fun e => haq (e ▸ hap)
  have hAB : Disjoint ({z, a} : Finset V) {b} := by simp [hzb.symm, hab.symm]
  obtain ⟨P, hP, hext⟩ := he _ (oκ_noSig sees {z, a} {b} p q hAB (by
    intro m hm n hn
    rw [mem_singleton.1 hn]
    rcases mem_insert.1 hm with rfl | hm
    · exact ⟨Or.inl hzp, Or.inl hzq⟩
    · rw [mem_singleton.1 hm]; exact ⟨Or.inl hap, Or.inr hbq⟩))
  have agP : ∀ (m : V), ¬ sees m p → ∀ (v v' w : Bool), ∀ r, sees m r →
      two p q v w r = two p q v' w r := by
    intro m hm v v' w r hr
    have : r ≠ p := fun e => hm (e ▸ hr)
    simp [two, this]
  have agQ : ∀ (m : V), ¬ sees m q → ∀ (v w w' : Bool), ∀ r, sees m r →
      two p q v w r = two p q v w' r := by
    intro m hm v w w' r hr
    have : r ≠ q := fun e => hm (e ▸ hr)
    by_cases h : r = p <;> simp [two, this, h]
  let y : Bool → Bool → V → V → Bool := fun w u m =>
    if m = a then two p q w false else if m = b then two p q false u else two p q false false
  have yz : ∀ w u, y w u z = two p q false false := fun w u => by simp [y, hza, hzb]
  have ya : ∀ w u, y w u a = two p q w false := fun w u => by simp [y]
  have yb : ∀ w u, y w u b = two p q false u := fun w u => by simp [y, hab.symm]
  have zmem : z ∈ ({z, a} : Finset V) := by simp
  have ab : ∀ w u, Sure (P (y w u)) fun g => xor (g a) (g b) = (w && u) := by
    intro w u g hg
    have := pair_fact sees {z, a} {b} p q hP hext (m := a) (n := b) (by simp) (Or.inr (by simp))
      hAB (two p q w u) (y w u)
      (fun r hr => by rw [ya]; exact agQ a haq _ _ _ r hr)
      (fun r hr => by rw [yb]; exact agP b hbp _ _ _ r hr) g hg
    simpa [two, hpq] using this
  have za : ∀ u, Sure (P (y false u)) fun g => g z = g a := by
    intro u g hg
    have := pair_fact sees {z, a} {b} p q hP hext (m := z) (n := a) zmem (Or.inl (by simp))
      hAB (two p q false false) (y false u) (by simp [yz]) (by simp [ya]) g hg
    simpa [hab] using this
  have zb : ∀ w, Sure (P (y w false)) fun g => g z = g b := by
    intro w g hg
    have := pair_fact sees {z, a} {b} p q hP hext (m := z) (n := b) zmem (Or.inr (by simp))
      hAB (two p q false false) (y w false) (by simp [yz]) (by simp [yb]) g hg
    simpa [two, hpq] using this
  have move : ∀ (m n : V) (w u w' u' : Bool), y w u m = y w' u' m → y w u n = y w' u' n →
      Sure (P (y w u)) (fun g => g m = g n) → Sure (P (y w' u')) (fun g => g m = g n) := by
    intro m n w u w' u' hm hn s
    refine s.transfer (hP.1 _).1 (hP.1 _).1 (F := {m, n}) (hP.2 _ _ _ ?_) ?_
    · intro j hj r _
      rcases mem_insert.1 hj with rfl | hj
      · rw [hm]
      · rw [mem_singleton.1 hj, hn]
    · intro g g' h e
      rwa [← h m (by simp), ← h n (by simp)]
  have s1 : Sure (P (y false true)) fun g => g z = g b := by
    intro g hg
    have h1 := za true g hg
    have h2 := ab false true g hg
    rw [h1]; simpa using h2
  have s2 : Sure (P (y true false)) fun g => g z = g a := by
    intro g hg
    have h1 := zb true g hg
    have h2 : (g a ^^ g b) = (true && false) := ab true false g hg
    rw [h1]
    revert h2
    cases g a <;> cases g b <;> simp
  have t1 := move z b false true true true (by rw [yz, yz]) (by rw [yb, yb]) s1
  have t2 := move z a true false true true (by rw [yz, yz]) (by rw [ya, ya]) s2
  obtain ⟨g, hg⟩ := exists_outcome (hP.1 (y true true))
  have h : (g a ^^ g b) = (true && true) := ab true true g hg
  rw [← t1 g hg, ← t2 g hg] at h
  simp at h

/-! ## Disjoint views -/

theorem extendable_of_apart (h : Apart sees) : Extendable sees := by
  intro κ hκ
  let glue : (V → V → Bool) → V → Bool := fun y i =>
    if e : ∃ j, sees j i then y e.choose i else false
  have gl : ∀ y j i, sees j i → glue y i = y j i := by
    intro y j i hj
    have e : ∃ j, sees j i := ⟨j, hj⟩
    have : e.choose = j := by
      by_contra ne
      exact h _ _ ne i e.choose_spec hj
    simp only [glue, dif_pos e, this]
  refine ⟨fun y => κ (glue y), ⟨fun y => hκ.1 _, fun F y y' hy g => ?_⟩, fun x g => ?_⟩
  · exact hκ.2 F _ _ (fun j hj i hi => by rw [gl y j i hi, gl y' j i hi, hy j hj i hi]) g
  · have := hκ.2 univ (glue fun _ => x) x (fun j _ i hi => gl (fun _ => x) j i hi) g
    rwa [marg_univ, marg_univ] at this

end R6.H6L.Extend

#print axioms R6.H6L.Extend.not_extendable_of_obsA
#print axioms R6.H6L.Extend.not_extendable_of_obsB
#print axioms R6.H6L.Extend.extendable_of_apart
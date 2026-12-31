import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
The axiom-of-choice strategy of the infinite hat game: definitions, winning, no-signalling.

Sources: arXiv:2604.20756v2 (the Comment), Def. 2.2, Def. 2.3 / Eq. (1), Thm 2.6 and Sec. 3;
arXiv:2206.08467v2, lines 94-106 (the strategy) and 184-192 (functional no-signalling).
Players are indexed by 0, 1, 2, ... as in the Comment; colours are `Bool`.
-/

open MeasureTheory

namespace HatChoice

/-- An assignment of hats; also the type of one player's input. -/
abbrev Hats := ℕ → Bool

/-- `x ~ y`: the sequences agree beyond some index. -/
def Tail (x y : Hats) : Prop := ∃ n, ∀ j, n < j → x j = y j

/-- What player `j` receives: `(x_{j+1}, x_{j+2}, ...)`. -/
def seen (x : Hats) (j : ℕ) : Hats := fun i => x (j + 1 + i)

/-- `u` with `j+1` zeros in front. -/
def prepend (j : ℕ) (u : Hats) : Hats := fun k => if k ≤ j then false else u (k - (j + 1))

/-- `g` sends each sequence to a chosen representative of its tail class. -/
structure IsChoice (g : Hats → Hats) : Prop where
  mem : ∀ x, Tail (g x) x
  const : ∀ x y, Tail x y → g x = g y

/-- The guess of player `j`, a function of that player's own input `u` only. -/
def guess (g : Hats → Hats) (j : ℕ) (u : Hats) : Bool := g (prepend j u) j

/-- The input-output map: from the joint input, one sequence per player, to the joint output. -/
def ioMap (g : Hats → Hats) (u : ℕ → Hats) : ℕ → Bool := fun j => guess g j (u j)

/-- Functional no-signalling: the `j`-th output depends only on the `j`-th input. -/
def FunctionalNS (f : (ℕ → Hats) → (ℕ → Bool)) : Prop :=
  ∀ j u v, u j = v j → f u j = f v j

/-- The marginal of `m` on the players in `U`. -/
noncomputable def marginal (m : Measure (ℕ → Bool)) (U : Set ℕ) : Measure (U → Bool) :=
  m.map (fun a (j : U) => a j)

/-- No-signalling for a family of measures indexed by joint inputs, Eq. (1) of the Comment. -/
def NoSignalling (e : (ℕ → Hats) → Measure (ℕ → Bool)) : Prop :=
  ∀ u v, marginal (e u) {j | u j = v j} = marginal (e v) {j | u j = v j}

/-- The empirical model of a function: point mass at its value. -/
noncomputable def model (f : (ℕ → Hats) → (ℕ → Bool)) (u : ℕ → Hats) : Measure (ℕ → Bool) :=
  Measure.dirac (f u)

theorem tail_equivalence : Equivalence Tail where
  refl _ := ⟨0, fun _ _ => rfl⟩
  symm := fun ⟨n, h⟩ => ⟨n, fun j hj => (h j hj).symm⟩
  trans := fun ⟨n, h⟩ ⟨m, k⟩ => ⟨max n m, fun j hj =>
    (h j (lt_of_le_of_lt (le_max_left _ _) hj)).trans
      (k j (lt_of_le_of_lt (le_max_right _ _) hj))⟩

/-- Tail equivalence is: the two sequences differ in finitely many places. -/
theorem tail_iff_finite (x y : Hats) : Tail x y ↔ {j | x j ≠ y j}.Finite := by
  constructor
  · rintro ⟨n, h⟩
    exact (Set.finite_Iic n).subset fun j hj => not_lt.1 fun hn => hj (h j hn)
  · intro h
    obtain ⟨n, hn⟩ := h.bddAbove
    exact ⟨n, fun j hj => by_contra fun hne => absurd (hn hne) (not_le.2 hj)⟩

/-- By the axiom of choice such a `g` exists, and the class of `z` may be represented by `z`. -/
theorem exists_isChoice (z : Hats) : ∃ g, IsChoice g ∧ g z = z := by
  classical
  let S : Setoid Hats := ⟨Tail, tail_equivalence⟩
  have ho : ∀ x, Tail (Quotient.mk S x).out x := fun x => Quotient.mk_out (s := S) x
  refine ⟨fun x => if Tail x z then z else (Quotient.mk S x).out, ⟨?_, ?_⟩, ?_⟩
  · intro x
    by_cases h : Tail x z
    · simpa [h] using tail_equivalence.symm h
    · simpa [h] using ho x
  · intro x y hxy
    have hq : Quotient.mk S x = Quotient.mk S y := Quotient.sound (s := S) hxy
    have hz : Tail x z ↔ Tail y z :=
      ⟨tail_equivalence.trans (tail_equivalence.symm hxy), tail_equivalence.trans hxy⟩
    simp only [hq, hz]
  · simp [tail_equivalence.refl z]

theorem prepend_seen_tail (x : Hats) (j : ℕ) : Tail (prepend j (seen x j)) x := by
  refine ⟨j, fun k hk => ?_⟩
  have h1 : ¬ k ≤ j := not_le.2 hk
  have h2 : j + 1 + (k - (j + 1)) = k := by omega
  simp [prepend, seen, h1, h2]

/-- On the game's inputs, player `j` outputs the `j`-th bit of the representative of `x`. -/
theorem guess_seen {g : Hats → Hats} (hg : IsChoice g) (x : Hats) (j : ℕ) :
    guess g j (seen x j) = g x j := by
  rw [guess, hg.const _ _ (prepend_seen_tail x j)]

/-- MAIN 1. For every hat assignment, all but finitely many players guess correctly. -/
theorem finite_losers {g : Hats → Hats} (hg : IsChoice g) (x : Hats) :
    {j | guess g j (seen x j) ≠ x j}.Finite := by
  simp only [guess_seen hg]
  exact (tail_iff_finite _ _).1 (hg.mem x)

/-- No bound on the number of losers holds for all `x`: every finite set is the exact set of
losers for some hat assignment. -/
theorem exists_losers_eq {g : Hats → Hats} (hg : IsChoice g) (s : Finset ℕ) :
    ∃ x, {j | guess g j (seen x j) ≠ x j} = (s : Set ℕ) := by
  let r := g fun _ => false
  let x : Hats := fun k => xor (r k) (decide (k ∈ s))
  have hx : Tail (fun _ => false) x := by
    refine tail_equivalence.trans (tail_equivalence.symm (hg.mem _)) ?_
    rw [tail_iff_finite]
    refine s.finite_toSet.subset fun j hj => ?_
    by_contra h
    exact hj (by simp [x, r, show j ∉ s from h])
  refine ⟨x, ?_⟩
  ext j
  rw [Set.mem_ofPred_eq, guess_seen hg, ← hg.const _ _ hx]
  by_cases h : j ∈ s <;> simp [x, r, h]

/-- MAIN 2. The strategy satisfies functional no-signalling (for any `g` at all). -/
theorem ioMap_functionalNS (g : Hats → Hats) : FunctionalNS (ioMap g) := by
  intro j u v h
  simp [ioMap, h]

/-- Thm 2.6 of the Comment, for the hat game's scenario: a functionally no-signalling map induces
a family of probability measures satisfying Eq. (1). No measurability of `f` is assumed. -/
theorem model_noSignalling {f : (ℕ → Hats) → (ℕ → Bool)} (hf : FunctionalNS f) :
    (∀ u, IsProbabilityMeasure (model f u)) ∧ NoSignalling (model f) := by
  refine ⟨fun u => by unfold model; infer_instance, fun u v => ?_⟩
  have hm : ∀ U : Set ℕ, Measurable (fun (a : ℕ → Bool) (j : U) => a j) := fun U => by fun_prop
  unfold marginal model
  rw [Measure.map_dirac' (hm _), Measure.map_dirac' (hm _)]
  congr 1
  funext j
  exact hf j u v j.2

/-- MAIN 3. The three properties together, for one strategy that exists by choice. -/
theorem choice_strategy_exists : ∃ g, IsChoice g ∧
    (∀ x, {j | guess g j (seen x j) ≠ x j}.Finite) ∧
    FunctionalNS (ioMap g) ∧ NoSignalling (model (ioMap g)) := by
  obtain ⟨g, hg, -⟩ := exists_isChoice fun _ => false
  exact ⟨g, hg, finite_losers hg, ioMap_functionalNS g,
    (model_noSignalling (ioMap_functionalNS g)).2⟩

/-- `NoSignalling` is a real condition: if every player outputs a bit of player 1's input, it fails. -/
theorem signalling_example : ¬ NoSignalling (model fun u _ => u 1 0) := by
  intro h
  let u : ℕ → Hats := fun _ _ => false
  let v : ℕ → Hats := fun j _ => decide (j = 1)
  have h0 : (0 : ℕ) ∈ {j | u j = v j} := by simp [u, v]
  have hm : Measurable (fun (a : ℕ → Bool) (j : {j | u j = v j}) => a j) := by fun_prop
  have h1 := h u v
  unfold marginal model at h1
  rw [Measure.map_dirac' hm, Measure.map_dirac' hm] at h1
  have h2 := congrArg (fun m => m {a | a ⟨0, h0⟩ = true}) h1
  have hs : MeasurableSet {a : {j | u j = v j} → Bool | a ⟨0, h0⟩ = true} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  simp [Measure.dirac_apply' _ hs, u, v] at h2

/-- A concrete case: some choice strategy represents the class of the zero sequence by itself, and
then on the hats (1,1,1,0,0,0,...) the losers are exactly players 0, 1, 2. -/
theorem example_three_losers : ∃ g, IsChoice g ∧
    {j | guess g j (seen (fun k => decide (k < 3)) j) ≠ decide (j < 3)} = {0, 1, 2} := by
  obtain ⟨g, hg, h0⟩ := exists_isChoice fun _ => false
  refine ⟨g, hg, ?_⟩
  have ht : Tail (fun k => decide (k < 3)) (fun _ => false) :=
    ⟨3, fun j hj => by simp; omega⟩
  ext j
  rw [Set.mem_ofPred_eq, guess_seen hg, hg.const _ _ ht, h0]
  simp
  omega

end HatChoice

#print axioms HatChoice.finite_losers
#print axioms HatChoice.exists_losers_eq
#print axioms HatChoice.ioMap_functionalNS
#print axioms HatChoice.model_noSignalling
#print axioms HatChoice.choice_strategy_exists
#print axioms HatChoice.signalling_example
#print axioms HatChoice.example_three_losers
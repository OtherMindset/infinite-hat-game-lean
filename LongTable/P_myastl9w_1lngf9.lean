import LongTable.P_myany8zn_wxdjxa
import LongTable.P_myao051j_2yh78e
import LongTable.P_myapo2zw_s4jzn7
import LongTable.P_myap8aa4_jbbwj4

/-! Witnesses that hypotheses can hold, and instances at named cases, for the round-8 theorems named
in the ledger. Each target's post is imported directly. Written and built by the coordinator. -/

universe u

namespace R8.COORD.Witness

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### The two patterns and the extension criteria -/

/-- Pattern (A) holds for the relation `seesEx` of the target's file: players `0` and `1` see hat
`2`, which player `2` misses, and player `2` sees hat `0`, which both miss. -/
theorem seesEx_obsA : R8.H8D.Count.ObsA R8.H8D.Count.seesEx :=
  ⟨0, 1, 2, 2, 0, by decide, by simp [R8.H8D.Count.seesEx], by simp [R8.H8D.Count.seesEx],
    by simp [R8.H8D.Count.seesEx], by simp [R8.H8D.Count.seesEx], by simp [R8.H8D.Count.seesEx],
    by simp [R8.H8D.Count.seesEx]⟩

/-- The same relation on a copy of the natural numbers in any universe. -/
def seesUp (j i : ULift.{u} ℕ) : Prop := R8.H8D.Count.seesEx j.down i.down

theorem exists_kernel_without_box_nonvacuous :
    ∃ (V : Type u) (sees : V → V → Prop), R8.H8D.Count.ObsA sees ∨ R8.H8D.Count.ObsB sees :=
  ⟨ULift ℕ, seesUp, Or.inl ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨2⟩, ⟨0⟩, by simp,
    by simp [seesUp, R8.H8D.Count.seesEx], by simp [seesUp, R8.H8D.Count.seesEx],
    by simp [seesUp, R8.H8D.Count.seesEx], by simp [seesUp, R8.H8D.Count.seesEx],
    by simp [seesUp, R8.H8D.Count.seesEx], by simp [seesUp, R8.H8D.Count.seesEx]⟩⟩

/-- The data and the hypothesis of `family_extendable_iff` and of `kernel_extendable_iff`. -/
theorem extendable_iff_nonvacuous : ∃ (V : Type u) (_ : V → V → Prop), Countable V :=
  ⟨ULift ℕ, fun _ _ => False, inferInstance⟩

/-- Players `0, 1, 2, ...` with the relation `seesEx`: not every no-signalling family of probability
laws on true colourings is extended by a no-signalling family of laws on reports. -/
theorem family_extendable_iff_instance :
    ¬ ∀ κ : (ℕ → Bool) → Measure (ℕ → Bool), (∀ x, IsProbabilityMeasure (κ x)) →
      R8.H8D.Count.NoSig R8.H8D.Count.seesEx κ →
        ∃ P, R8.H8D.Count.Extends R8.H8D.Count.seesEx P κ :=
  fun H => ((R8.H8D.Family.family_extendable_iff R8.H8D.Count.seesEx).1 H).1 seesEx_obsA

/-! ### Nested views -/

theorem kernel_extends_of_nested_nonvacuous :
    ∃ (V : Type u) (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool)),
      Countable V ∧ (∀ k l, (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i)) ∧
        IsMarkovKernel κ ∧ R8.H8D.Count.NoSig sees κ :=
  ⟨ULift ℕ, fun _ _ => False, Kernel.const _ (Measure.dirac fun _ => false), inferInstance,
    fun _ _ => Or.inl fun _ h => h.elim, inferInstance, fun _ _ _ _ => rfl⟩

/-- The infinite hat game, where player `j` sees every later hat: the kernel in which every player
answers the colour of the next hat is extended by a Markov kernel on reports. Here through the
theorem on nested views. -/
theorem kernel_extends_of_nested_instance :
    ∃ β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool), IsMarkovKernel β ∧
      R8.H8D.Count.Extends (fun j i : ℕ => j < i) β R8.H8F.Cored.copyNext :=
  R8.H8F.Cored.kernel_extends_of_nested
    (fun k l => (le_total k l).symm.imp (fun h _ hi => h.trans_lt hi) fun h _ hi => h.trans_lt hi)
    R8.H8F.Cored.copyNext R8.H8F.Cored.copyNext_noSig

/-! ### The full-sight box -/

/-- The data and the hypotheses of `exists_box` and of `box_winLaw`. -/
theorem box_nonvacuous : ∃ (V : Type u), Countable V ∧ Nonempty V :=
  ⟨ULift ℕ, inferInstance, inferInstance⟩

theorem box_noSig_set_nonvacuous :
    ∃ (V : Type u) (U : Set V) (y y' : V → V → Bool), Countable V ∧
      ∀ j ∈ U, ∀ i, j ≠ i → y j i = y' j i :=
  ⟨ULift ℕ, Set.univ, fun _ _ => false, fun _ _ => false, inferInstance, fun _ _ _ _ => rfl⟩

/-- Players `0, 1, 2, ...`: on true reports with fair hats the pattern of winners is "all win" with
probability `1/2` and "all lose" with probability `1/2`. -/
theorem box_winLaw_instance :
    R3.H3.winLaw (R5.H5.Box.onColours (R8.H8G.Box.box ℕ)) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ => true) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ => false) :=
  R8.H8G.Box.box_winLaw

/-- Players `0, 1, 2, ...`: what each player is told about their own hat does not change the joint
law of all the guesses. -/
theorem box_noSig_set_instance :
    (R8.H8G.Box.box ℕ fun _ _ => false).map (Set.univ : Set ℕ).domRestrict =
      (R8.H8G.Box.box ℕ fun j i => decide (j = i)).map (Set.univ : Set ℕ).domRestrict :=
  R8.H8G.Box.box_noSig_set Set.univ _ _ fun _ _ _ h => (decide_eq_false h).symm

end R8.COORD.Witness

#print axioms R8.COORD.Witness.exists_kernel_without_box_nonvacuous
#print axioms R8.COORD.Witness.extendable_iff_nonvacuous
#print axioms R8.COORD.Witness.family_extendable_iff_instance
#print axioms R8.COORD.Witness.kernel_extends_of_nested_nonvacuous
#print axioms R8.COORD.Witness.kernel_extends_of_nested_instance
#print axioms R8.COORD.Witness.box_nonvacuous
#print axioms R8.COORD.Witness.box_noSig_set_nonvacuous
#print axioms R8.COORD.Witness.box_winLaw_instance
#print axioms R8.COORD.Witness.box_noSig_set_instance
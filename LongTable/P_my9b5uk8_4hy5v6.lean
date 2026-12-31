import LongTable.P_my97tcuq_zapemp

/-!
# Flip symmetry of the win pattern needs independent hats

Two players who see nothing, hats that are always equal, each hat fair: guessing `true` makes both
players win together or lose together, so the law of the winners is not sight-symmetric.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open R3.H3

namespace R4.H4.Law

/-- Nobody sees anything. -/
def blind : Bool → Bool → Prop := fun _ _ => False

/-- One fair coin gives the colour of both hats. -/
noncomputable def equalHats : Measure (Bool → Bool) := HatGame.fair.map fun c _ => c

/-- Both players always guess `true`. -/
def guessTrue : (Bool → Bool) → Bool → Bool := fun _ _ => true

lemma measurable_const_pair : Measurable fun (c : Bool) (_ : Bool) => c := measurable_of_countable _

theorem equalHats_isProbability : IsProbabilityMeasure equalHats :=
  ⟨by rw [equalHats, Measure.map_apply measurable_const_pair .univ, Set.preimage_univ]; exact measure_univ⟩

theorem equalHats_marginal (i : Bool) : equalHats.map (fun x => x i) = HatGame.fair := by
  rw [equalHats, Measure.map_map (measurable_pi_apply i) measurable_const_pair]
  exact Measure.map_id

theorem guessTrue_isStrategy : IsStrategy blind guessTrue := ⟨measurable_const, fun _ _ _ _ => rfl⟩

/-- The law of the winners. -/
noncomputable def winnersLaw : Measure (Bool → Bool) :=
  (equalHats.map fun x => (x, guessTrue x)).map wins

lemma winnersLaw_eq : winnersLaw = HatGame.fair.map fun c _ => c := by
  have m1 : Measurable fun x : Bool → Bool => (x, guessTrue x) := measurable_id.prodMk measurable_const
  rw [winnersLaw, equalHats, Measure.map_map m1 measurable_const_pair,
    Measure.map_map measurable_wins (m1.comp measurable_const_pair)]
  congr 1
  funext c i
  cases c <;> simp [wins, guessTrue]

/-- **Independence of the hats is needed.** -/
theorem winnersLaw_not_sightSym : ¬ SightSym blind winnersLaw := by
  intro h
  have h1 := h Finset.univ true (Finset.mem_univ _) fun _ _ hs => hs
  have mr := measurable_restr (V := Bool) Finset.univ
  let F : Finset Bool := Finset.univ
  let T : Set (F → Bool) := {c | c ⟨true, Finset.mem_univ _⟩ = c ⟨false, Finset.mem_univ _⟩}
  have mT : MeasurableSet T := (Set.toFinite T).measurableSet
  have h2 := congrArg (fun m => m T) h1
  simp only [Measure.map_apply mr mT, Measure.map_apply (measurable_flip1 true) (mr mT), winnersLaw_eq] at h2
  rw [Measure.map_apply measurable_const_pair (measurable_flip1 true (mr mT)),
    Measure.map_apply measurable_const_pair (mr mT)] at h2
  have e1 : (fun (c : Bool) (_ : Bool) => c) ⁻¹' (flip1 true ⁻¹' (Finset.univ.restrict ⁻¹' T)) = ∅ := by
    ext c
    change flip1 true (fun _ => c) true = flip1 true (fun _ => c) false ↔ False
    cases c <;> simp [flip1]
  have e2 : (fun (c : Bool) (_ : Bool) => c) ⁻¹' (Finset.univ.restrict ⁻¹' T) = Set.univ := by
    ext c
    change c = c ↔ True
    simp
  rw [e1, e2, measure_empty, measure_univ] at h2
  exact zero_ne_one h2

end R4.H4.Law

#print axioms R4.H4.Law.equalHats_isProbability
#print axioms R4.H4.Law.equalHats_marginal
#print axioms R4.H4.Law.guessTrue_isStrategy
#print axioms R4.H4.Law.winnersLaw_not_sightSym
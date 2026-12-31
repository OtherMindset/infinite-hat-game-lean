import LongTable.P_my97tcuq_zapemp

/-!
The hats must be independent and fair in `win_laws_exactly`: a two-player example with fair hats
that are equal.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace R4.H4L.Law

open R3.H3 HatGame

/-- Both hats have the colour of one fair coin. -/
noncomputable def rho : Measure (Bool → Bool) := fair.map fun c _ => c

/-- Both players guess `true`. -/
def f (_ : Bool → Bool) : Bool → Bool := fun _ => true

instance : IsProbabilityMeasure rho := by unfold rho; infer_instance

/-- **Fair hats that are not independent break sight symmetry.** -/
theorem equal_hats_not_sightSym :
    IsProbabilityMeasure rho ∧ (∀ i, rho.map (fun x => x i) = fair) ∧
      IsStrategy (fun _ _ : Bool => False) f ∧
      ¬ SightSym (fun _ _ : Bool => False) ((rho.map fun x => (x, f x)).map wins) := by
  have mk : Measurable fun (c : Bool) (_ : Bool) => c := measurable_of_countable _
  have mf : Measurable f := measurable_const
  have mp : Measurable fun x : Bool → Bool => (x, f x) := measurable_id.prodMk mf
  refine ⟨inferInstance, fun i => ?_, ⟨mf, fun _ _ _ _ => rfl⟩, fun h => ?_⟩
  · unfold rho
    rw [Measure.map_map (measurable_pi_apply i) mk]
    exact Measure.map_id
  have mW : Measurable fun c : Bool => wins ((fun _ : Bool => c), f fun _ => c) :=
    measurable_of_countable _
  have e : (rho.map fun x => (x, f x)).map wins =
      fair.map fun c => wins ((fun _ : Bool => c), f fun _ => c) := by
    unfold rho
    rw [Measure.map_map measurable_wins mp, Measure.map_map (measurable_wins.comp mp) mk]
    rfl
  obtain ⟨U, hU⟩ : ∃ U : Finset Bool, U = Finset.univ := ⟨_, rfl⟩
  have m0 : false ∈ U := hU ▸ Finset.mem_univ _
  have m1 : true ∈ U := hU ▸ Finset.mem_univ _
  have hF := h U false m0 (fun _ _ => id)
  rw [e] at hF
  have mr := measurable_restr U
  have mfl := measurable_flip1 (V := Bool) false
  -- the event that the two players have the same result
  let E : Set (U → Bool) := {d | d ⟨false, m0⟩ = d ⟨true, m1⟩}
  have mE : MeasurableSet E := (Set.toFinite E).measurableSet
  have key := congrArg (fun m : Measure (U → Bool) => m E) hF
  simp only at key
  rw [Measure.map_apply mr mE, Measure.map_apply mfl (mr mE), Measure.map_apply mr mE,
    Measure.map_apply mW (mfl (mr mE)), Measure.map_apply mW (mr mE)] at key
  have l : (fun c : Bool => wins ((fun _ : Bool => c), f fun _ => c)) ⁻¹'
      (flip1 false ⁻¹' (U.restrict ⁻¹' E)) = ∅ := by
    ext c; cases c <;> simp [E, wins, f, flip1, Finset.restrict]
  have r : (fun c : Bool => wins ((fun _ : Bool => c), f fun _ => c)) ⁻¹'
      (U.restrict ⁻¹' E) = Set.univ := by
    ext c; cases c <;> simp [E, wins, f, Finset.restrict]
  have one : fair Set.univ = 1 := measure_univ
  rw [l, r, measure_empty, one] at key
  exact zero_ne_one key

end R4.H4L.Law

#print axioms R4.H4L.Law.equal_hats_not_sightSym
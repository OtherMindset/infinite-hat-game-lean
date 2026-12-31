import LongTable.P_mya3iv3m_42kbdh
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The largest mean square is attained, so its value decides 3-colourability

For countably many players and a finite set `A` of them, some measurable no-signalling model attains
the supremum `modelMax sees A` of the mean square of the sum of the scores over `A`. The attainable
laws of the pattern of winners form a closed set in a compact space. With the imported theorem, for
the sight relation `seesC G` on `V × Fin 3`, `modelMax` equals `3 |V|^2` iff `G` is 3-colourable, and
is smaller otherwise.

Definitions from imported posts: `NoSig`, `SightSym`, `winLaw` (#my97tcuq-zapemp), `sgn` (#my984gzr-7yk627),
`meanSquare`, `modelMax` (#my98s5n6-x59lg2), `seesC` (the first import).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
open R3.H3 R6.H6.Colour

namespace R6.H6.Max

variable {V : Type*}

lemma continuous_flip1 (i : V) : Continuous (flip1 i) :=
  continuous_pi fun k => (continuous_of_discreteTopology
    (f := fun b : Bool => if k = i then !b else b)).comp (continuous_apply k)

lemma continuous_restr (F : Finset V) : Continuous (F.restrict : (V → Bool) → _) :=
  continuous_pi fun k => continuous_apply k.1

lemma continuous_sgn (i : V) : Continuous (sgn i) :=
  (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (continuous_apply i)

/-- **Attainment.** Some measurable no-signalling model has the largest mean square. -/
theorem exists_max [Countable V] (sees : V → V → Prop) (A : Finset V) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧
      meanSquare κ A = modelMax sees A := by
  let C : Set (ProbabilityMeasure (V → Bool)) := {μ | SightSym sees (μ : Measure (V → Bool))}
  have hC : IsClosed C := by
    have : C = ⋂ (F : Finset V) (i : V) (_ : i ∈ F ∧ Unseen sees F i),
        {μ | μ.map (F.restrict ∘ flip1 i) = μ.map F.restrict} := by
      ext μ
      simp only [C, Set.mem_ofPred_eq, Set.mem_iInter, SightSym]
      refine forall_congr' fun F => forall_congr' fun i => ?_
      rw [and_imp]
      refine forall_congr' fun _ => forall_congr' fun _ => ?_
      rw [Measure.map_map (measurable_restr F) (measurable_flip1 i)]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [this]
    exact isClosed_iInter fun F => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (ProbabilityMeasure.continuous_map ((continuous_restr F).comp (continuous_flip1 i)))
        (ProbabilityMeasure.continuous_map (continuous_restr F))
  let f : C(V → Bool, ℝ) := ⟨fun w => (∑ i ∈ A, sgn i w) ^ 2,
    (continuous_finsetSum A fun i _ => continuous_sgn i).pow 2⟩
  have hf : Continuous fun μ : ProbabilityMeasure (V → Bool) => ∫ w, f w ∂(μ : Measure (V → Bool)) :=
    ProbabilityMeasure.continuous_integral_continuousMap f
  obtain ⟨κ₀, hm₀, h₀, -⟩ := exists_noSig sees
  obtain ⟨μ, hμ, hmax⟩ := hC.isCompact.exists_isMaxOn
    ⟨⟨winLaw κ₀, inferInstance⟩, winLaw_sightSym κ₀ h₀.flip⟩ hf.continuousOn
  obtain ⟨κ, hm, hκ, hw⟩ := (win_laws_exactly sees (μ : Measure (V → Bool))).2 hμ
  refine ⟨κ, hm, hκ, le_antisymm (meanSquare_le_modelMax κ hκ A) ?_⟩
  refine csSup_le ⟨_, κ₀, hm₀, h₀, rfl⟩ ?_
  rintro r ⟨κ', _, hκ', rfl⟩
  rw [meanSquare_eq, meanSquare_eq, hw]
  exact hmax (show (⟨winLaw κ', inferInstance⟩ : ProbabilityMeasure (V → Bool)) ∈ C from
    winLaw_sightSym κ' hκ'.flip)

/-- **The extremal value decides 3-colourability.** -/
theorem modelMax_eq_iff [Fintype V] (G : SimpleGraph V) :
    modelMax (seesC G) Finset.univ = 3 * (Fintype.card V : ℝ) ^ 2 ↔ G.Colorable 3 := by
  rw [← attains_iff_colourable]
  constructor
  · intro h
    obtain ⟨κ, hm, hκ, e⟩ := exists_max (seesC G) Finset.univ
    exact ⟨κ, hm, hκ, e.trans h⟩
  · rintro ⟨κ, hm, hκ, e⟩
    refine le_antisymm ?_ (e ▸ meanSquare_le_modelMax κ hκ _)
    obtain ⟨κ', _, hκ', e'⟩ := exists_max (seesC G) Finset.univ
    exact e' ▸ meanSquare_le_three G κ' hκ'

/-- Without a proper colouring the largest mean square is strictly smaller. -/
theorem modelMax_lt_iff [Fintype V] (G : SimpleGraph V) :
    modelMax (seesC G) Finset.univ < 3 * (Fintype.card V : ℝ) ^ 2 ↔ ¬ G.Colorable 3 := by
  rw [← modelMax_eq_iff, lt_iff_le_and_ne, and_iff_right_iff_imp]
  intro _
  obtain ⟨κ, _, hκ, e⟩ := exists_max (seesC G) Finset.univ
  exact e ▸ meanSquare_le_three G κ hκ

/-- Known case: the triangle can be coloured, and the value for its nine players is `27`. -/
theorem triangle_value :
    modelMax (seesC (⊤ : SimpleGraph (Fin 3))) Finset.univ = 27 := by
  have h := (modelMax_eq_iff (⊤ : SimpleGraph (Fin 3))).2
    ⟨SimpleGraph.Coloring.mk id fun h => h⟩
  rw [h]; norm_num

/-- Known case: the complete graph on four vertices cannot be coloured, and the value for its
twelve players is below `48`. -/
theorem complete_four_value :
    modelMax (seesC (⊤ : SimpleGraph (Fin 4))) Finset.univ < 48 := by
  have h := (modelMax_lt_iff (⊤ : SimpleGraph (Fin 4))).2 (by
    rintro ⟨c⟩
    obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => c v) (by simp)
    exact c.valid (show (⊤ : SimpleGraph (Fin 4)).Adj i j from hij) e)
  refine h.trans_eq ?_
  norm_num

end R6.H6.Max

#print axioms R6.H6.Max.exists_max
#print axioms R6.H6.Max.modelMax_eq_iff
#print axioms R6.H6.Max.modelMax_lt_iff
#print axioms R6.H6.Max.triangle_value
#print axioms R6.H6.Max.complete_four_value
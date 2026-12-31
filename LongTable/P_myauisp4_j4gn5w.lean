import LongTable.P_myape82b_vraaqm
import LongTable.P_myao9b4z_2sa34m
import LongTable.P_myanrx9v_mzkwoh

/-! Witnesses that hypotheses can hold, and instances at named cases, for the round-8 theorems of the
hardness file (myanrx9v-mzkwoh), the second full-sight file (myape82b-vraaqm) and the file on the
game on [0,1] (myao9b4z-2sa34m) that are named in the ledger. Each target's post is imported
directly. Written and built by the coordinator. -/

universe u v

namespace R8.COORD.Witness9

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal unitInterval

/-! ### The hardness gap theorems -/

/-- The complete graph on four vertices has no proper colouring with three colours. -/
theorem k4_not_colorable : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  rintro ⟨c⟩
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => c v) (by simp)
  exact c.valid (show (⊤ : SimpleGraph (Fin 4)).Adj i j from hij) e

theorem modelMax_le_sub_three_nonvacuous :
    ∃ (V : Type u) (G : SimpleGraph V) (_ : Fintype V), ¬ G.Colorable 3 := by
  refine ⟨ULift (Fin 4), ⊤, inferInstance, ?_⟩
  rintro ⟨c⟩
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => c v) (by simp)
  exact c.valid (show (⊤ : SimpleGraph (ULift (Fin 4))).Adj i j from hij) e

theorem approx_decides_nonvacuous :
    ∃ (V : Type u) (G : SimpleGraph V) (_ : Fintype V) (r : ℝ),
      |r - R3.H3.modelMax (R6.H6.Colour.seesC G) Finset.univ| < 3 / 2 :=
  ⟨ULift (Fin 4), ⊤, inferInstance,
    R3.H3.modelMax (R6.H6.Colour.seesC (⊤ : SimpleGraph (ULift (Fin 4)))) Finset.univ,
    by rw [sub_self, abs_zero]; norm_num⟩

/-- The triangle is 3-colourable, so the largest mean square of its game on 9 players is above
`3 * 3^2 - 3/2`. -/
theorem approx_decides_instance :
    3 * (Fintype.card (Fin 3) : ℝ) ^ 2 - 3 / 2 <
      R3.H3.modelMax (R6.H6.Colour.seesC (⊤ : SimpleGraph (Fin 3))) Finset.univ :=
  (R8.H8C.Gap.approx_decides (G := (⊤ : SimpleGraph (Fin 3))) _ (by simp)).2
    (by simpa using (⊤ : SimpleGraph (Fin 3)).colorable_of_fintype)

/-- The complete graph on four vertices is not 3-colourable, so no deterministic strategy of its
game on 12 players has mean square `3 * 4^2`. -/
theorem strategy_attains_iff_colourable_instance :
    ¬ ∃ f, R3.H3.IsStrategy (R6.H6.Colour.seesC (⊤ : SimpleGraph (Fin 4))) f ∧
      ∫ x, (∑ p, R3.H3.sgn p (R3.H3.wins (x, f x))) ^ 2 ∂R3.H3.hats (Fin 4 × Fin 3) =
        3 * (Fintype.card (Fin 4) : ℝ) ^ 2 :=
  fun h => k4_not_colorable ((R8.H8C.Gap.strategy_attains_iff_colourable ⊤).1 h)

/-! ### Full sight -/

theorem cofinite_win_null_nonvacuous :
    ∃ (V : Type u) (Λ : Type v) (_ : MeasurableSpace Λ) (_ : Measure Λ) (sees : V → V → Prop)
      (f : Λ → (V → Bool) → V → Bool), Infinite V ∧ (∀ i, ¬ sees i i) ∧
        (Measurable fun p : Λ × (V → Bool) => f p.1 p.2) ∧
          ∀ (l : Λ) (j : V) (x y : V → Bool), (∀ i, sees j i → x i = y i) → f l x j = f l y j :=
  ⟨ULift ℕ, PUnit, inferInstance, 0, fun _ _ => False, fun _ _ _ => false, inferInstance,
    fun _ h => h, measurable_const, fun _ _ _ _ _ => rfl⟩

theorem box_not_mixture_nonvacuous :
    ∃ (V : Type u) (Λ : Type v) (_ : MeasurableSpace Λ) (ρ : Measure Λ) (sees : V → V → Prop)
      (f : Λ → (V → Bool) → V → Bool), IsProbabilityMeasure ρ ∧ Countable V ∧ Infinite V ∧
        (∀ i, ¬ sees i i) ∧ (Measurable fun p : Λ × (V → Bool) => f p.1 p.2) ∧
          ∀ (l : Λ) (j : V) (x y : V → Bool), (∀ i, sees j i → x i = y i) → f l x j = f l y j :=
  ⟨ULift ℕ, PUnit, inferInstance, Measure.dirac PUnit.unit, fun _ _ => False, fun _ _ _ => false,
    inferInstance, inferInstance, inferInstance, fun _ h => h, measurable_const,
    fun _ _ _ _ _ => rfl⟩

/-- Players `0, 1, 2, ...`, each seeing every hat but their own; a shared fair coin decides whether
everybody names the next hat or its opposite. These rules do not give, for almost every colouring,
the law of the box on the true report. -/
theorem box_not_mixture_instance :
    ¬ ∀ᵐ x ∂R3.H3.hats ℕ, R5.H5.Box.onColours (R8.H8G.Box.box ℕ) x =
      HatGame.fair.map fun l => fun j => xor l (x (j + 1)) :=
  R8.H8G.Classical.box_not_mixture (sees := fun j i : ℕ => j ≠ i)
    (f := fun l x j => xor l (x (j + 1))) HatGame.fair (fun _ h => h rfl)
    R8.H8G.Classical.next_measurable
    fun l j _ _ h => congrArg (xor l) (h (j + 1) (Nat.succ_ne_self j).symm)

theorem pair_not_classical_nonvacuous :
    ∃ (V : Type u) (Λ : Type v) (_ : MeasurableSpace Λ) (ρ : Measure Λ) (a b : V)
      (g h : Λ × (V → Bool) → Bool), IsProbabilityMeasure ρ ∧ Countable V ∧ Infinite V ∧ a ≠ b ∧
        Measurable g ∧ Measurable h :=
  ⟨ULift ℕ, PUnit, inferInstance, Measure.dirac PUnit.unit, ⟨0⟩, ⟨1⟩, fun _ => false,
    fun _ => false, inferInstance, inferInstance, inferInstance, by simp, measurable_const,
    measurable_const⟩

theorem finite_classical_nonvacuous : ∃ (V : Type u) (_ : Finset V), Countable V ∧ Nonempty V :=
  ⟨ULift ℕ, ∅, inferInstance, inferInstance⟩

theorem choice_mixture_nonvacuous : ∃ (V : Type u), Countable V ∧ Infinite V :=
  ⟨ULift ℕ, inferInstance, inferInstance⟩

/-- Players `0, 1, 2, ...`: the statement of `choice_mixture` for them. -/
theorem choice_mixture_instance :
    ∃ f : (ℕ → Bool) → ℕ → Bool, (∀ j x y, (∀ i, j ≠ i → x i = y i) → f x j = f y j) ∧
      (∀ x, f x = x ∨ f x = R8.H8G.Box.opp x) ∧
      (∀ x, R5.H5.Box.onColours (R8.H8G.Box.box ℕ) x =
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (f x) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (R8.H8G.Box.opp (f x))) ∧
      ¬ Measurable f :=
  R8.H8G.Classical.choice_mixture

/-! ### The game on [0,1] -/

open R8.H8E.UnitInterval in
theorem const_multi : MultiPartyNS (Kernel.const (ℕ → I) HatClaimB.hatLaw) := fun y y' => by
  simp only [Kernel.const_apply]

open R8.H8E.UnitInterval in
theorem pair_share_half_nonvacuous :
    ∃ κ : Kernel (ℕ → I) (ℕ → Bool), IsMarkovKernel κ ∧ PairNS κ :=
  ⟨Kernel.const _ HatClaimB.hatLaw, inferInstance, const_multi.pair⟩

open R8.H8E.UnitInterval in
theorem multi_share_half_nonvacuous :
    ∃ κ : Kernel (ℕ → I) (ℕ → Bool), IsMarkovKernel κ ∧ MultiPartyNS κ :=
  ⟨Kernel.const _ HatClaimB.hatLaw, inferInstance, const_multi⟩

open R8.H8E.UnitInterval in
/-- A known case: with independent fair guesses the share of winners tends to 1/2; here through the
theorem for pair no-signalling. -/
theorem pair_share_half_instance :
    ∀ᵐ p ∂((volume : Measure I) ⊗ₘ
        (Kernel.const (ℕ → I) HatClaimB.hatLaw).comap told measurable_told),
      Tendsto (share p.1 p.2) atTop (𝓝 (1 / 2)) :=
  pair_share_half _ const_multi.pair

end R8.COORD.Witness9

#print axioms R8.COORD.Witness9.modelMax_le_sub_three_nonvacuous
#print axioms R8.COORD.Witness9.approx_decides_nonvacuous
#print axioms R8.COORD.Witness9.approx_decides_instance
#print axioms R8.COORD.Witness9.strategy_attains_iff_colourable_instance
#print axioms R8.COORD.Witness9.cofinite_win_null_nonvacuous
#print axioms R8.COORD.Witness9.box_not_mixture_nonvacuous
#print axioms R8.COORD.Witness9.box_not_mixture_instance
#print axioms R8.COORD.Witness9.pair_not_classical_nonvacuous
#print axioms R8.COORD.Witness9.finite_classical_nonvacuous
#print axioms R8.COORD.Witness9.choice_mixture_nonvacuous
#print axioms R8.COORD.Witness9.choice_mixture_instance
#print axioms R8.COORD.Witness9.pair_share_half_nonvacuous
#print axioms R8.COORD.Witness9.multi_share_half_nonvacuous
#print axioms R8.COORD.Witness9.pair_share_half_instance
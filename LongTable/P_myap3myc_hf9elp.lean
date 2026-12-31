import LongTable.P_my984gzr_7yk627
import LongTable.P_my9b0xh9_dfcaeb
import LongTable.P_my9asgd2_dc1wu7
import LongTable.P_my9asfxl_sgycg2
import LongTable.P_my9asfdl_sb63lk
import LongTable.P_my9aleup_z4dn34
import LongTable.P_my9ar4tm_5r4ypx
import LongTable.P_my97tcuq_zapemp
import LongTable.P_my9ahx14_3n3pgf
import LongTable.P_my98jc7c_4pw8n2
import Mathlib.Analysis.Real.Pi.Bounds

/-! Witnesses that hypotheses can hold, and instances, for earlier theorems at this table. The case
used throughout: countably many players who see nothing, each guessing "false" whatever the hats.
The definitions used in the statements come from the imported posts. -/

universe u v

namespace R8.H8B.OpenA

open MeasureTheory ProbabilityTheory Filter Topology R3.H3
open R4.H4.Series
open scoped ENNReal Classical

/-- Nobody sees anything. -/
def blind (V : Type u) : V → V → Prop := fun _ _ => False

/-- Every player guesses "false". -/
noncomputable def lazy (V : Type u) : Kernel (V → Bool) (V → Bool) :=
  Kernel.const _ (Measure.dirac fun _ => false)

instance (V : Type u) : IsMarkovKernel (lazy V) := by unfold lazy; infer_instance

theorem lazy_noSig (V : Type u) : NoSig (blind V) (lazy V) := fun _ _ _ _ => rfl

theorem blind_irrefl (V : Type u) : ∀ i : V, ¬ blind V i i := fun _ h => h

theorem up_inj : Function.Injective (ULift.up : ℕ → ULift.{u} ℕ) := ULift.up_injective

theorem up_bij : Function.Bijective (ULift.up : ℕ → ULift.{u} ℕ) :=
  ⟨ULift.up_injective, fun x => ⟨x.down, rfl⟩⟩

theorem clique_one (V : Type u) (C : Finset V) (h : MutualClique (blind V) C) : C.card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb => by
    by_contra hab
    exact (h a ha b hb hab).1

theorem breaking (V : Type u) {ι : Type v} (b : V → ι) :
    R4.H4.Tail.CycleBreaking (blind V) b := fun _ ⟨i, hi⟩ _ => ⟨i, hi, fun _ _ h => h⟩

theorem sq_sum_le_nonvacuous :
    ∃ (V : Type u) (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (sees : V → V → Prop)
      (s : V → Ω → ℝ) (k : ℕ) (A : Finset V),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (s i)) ∧ (∀ i ω, |s i ω| = 1) ∧
      (∀ i j, i ≠ j → ¬ (sees i j ∧ sees j i) → ∫ ω, s i ω * s j ω ∂P = 0) ∧
      (∀ C ⊆ A, MutualClique sees C → C.card ≤ k) :=
  ⟨PUnit, PUnit, inferInstance, Measure.dirac PUnit.unit, blind _, fun _ _ => 1, 1,
    {PUnit.unit}, inferInstance, fun _ => measurable_const, fun _ _ => abs_one,
    fun i j h => absurd (Subsingleton.elim i j) h, fun C _ h => clique_one _ C h⟩

/-- One player who sees nothing, score `1`: the mean square of the sum is at most `4`. -/
theorem sq_sum_le_instance :
    ∫ _ω : PUnit, (∑ _i ∈ ({PUnit.unit} : Finset PUnit), (1 : ℝ)) ^ 2 ∂Measure.dirac PUnit.unit
      ≤ 4 * (({PUnit.unit} : Finset PUnit).card : ℝ) ^ (2 - 2 / (2 : ℝ) ^ 1) :=
  R3.H3.sq_sum_le (P := Measure.dirac PUnit.unit) (sees := blind PUnit) (s := fun _ _ => (1 : ℝ))
    (fun _ => measurable_const) (fun _ _ => abs_one)
    (fun i j h => absurd (Subsingleton.elim i j) h) 1 {PUnit.unit} (fun C _ h => clique_one _ C h)

theorem pairMarginals_nonvacuous :
    ∃ (V : Type u) (law : (V → Bool) → Measure (V → Bool)) (sees : V → V → Prop) (k : ℕ)
      (u : ℕ → V),
      (∀ x, IsProbabilityMeasure (law x)) ∧ (∀ i, ¬ sees i i) ∧
      (∀ C : Finset V, MutualClique sees C → C.card ≤ k) ∧
      R4.H4L.PairWeak.PairMeas law ∧ R4.H4L.PairWeak.PairNoSig sees law ∧ Function.Injective u :=
  ⟨ULift ℕ, fun _ => Measure.dirac fun _ => false, blind _, 1, ULift.up,
    fun _ => inferInstance, blind_irrefl _, clique_one _, fun _ _ => aemeasurable_const,
    fun _ _ _ _ _ => Eventually.of_forall fun _ => rfl, up_inj⟩

theorem pairMarginals_instance :
    ∀ᵐ (x : ℕ → Bool) ∂hats ℕ, ∀ᵐ a ∂(Measure.dirac fun _ : ℕ => false),
      Tendsto (fun n => (winCount id n (x, a) : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  R4.H4L.PairWeak.share_tendsto_half_pairMarginals
    (fun _ : ℕ → Bool => Measure.dirac fun _ : ℕ => false) (sees := blind ℕ) (blind_irrefl _) 1
    (clique_one _) (fun _ _ => aemeasurable_const)
    (fun _ _ _ _ _ => Eventually.of_forall fun _ => rfl) id Function.injective_id

theorem pair_nonvacuous :
    ∃ (V : Type u) (sees : V → V → Prop) (k : ℕ) (κ : Kernel (V → Bool) (V → Bool))
      (u : ℕ → V),
      (∀ i, ¬ sees i i) ∧ (∀ C : Finset V, MutualClique sees C → C.card ≤ k) ∧
      IsMarkovKernel κ ∧ R3.H3L.Pair.FlipNoSig2 sees κ ∧ Function.Injective u :=
  ⟨ULift ℕ, blind _, 1, lazy _, ULift.up, blind_irrefl _, clique_one _, inferInstance,
    fun F _ => (lazy_noSig _).flip F, up_inj⟩

/-- Nobody sees anything: in every no-signalling model the share of winners tends to `1/2`. -/
theorem pair_instance (κ : Kernel (ℕ → Bool) (ℕ → Bool)) (hκ : IsMarkovKernel κ)
    (h : NoSig (blind ℕ) κ) (u : ℕ → ℕ) (hu : Function.Injective u) :
    ∀ᵐ p ∂play κ, Tendsto (fun n => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  R4.CARD.Pair.share_tendsto_half_pair (blind_irrefl ℕ) 1 (clique_one _) κ
    (fun F _ => h.flip F) u hu

theorem pair_instance_lazy :
    ∀ᵐ p ∂play (lazy ℕ), Tendsto (fun n => (winCount id n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  R4.CARD.Pair.share_tendsto_half_pair (blind_irrefl ℕ) 1 (clique_one _) (lazy ℕ)
    (fun F _ => (lazy_noSig _).flip F) id Function.injective_id

theorem meanSquare_iff_nonvacuous :
    ∃ (V : Type u) (sees : V → V → Prop) (u : ℕ → V),
      (∀ i, ¬ sees i i) ∧ Function.Injective u :=
  ⟨ULift ℕ, blind _, ULift.up, blind_irrefl _, up_inj⟩

theorem modelMax_bounds_nonvacuous :
    ∃ (V : Type u) (sees : V → V → Prop) (_ : Finset V), ∀ i, ¬ sees i i :=
  ⟨ULift ℕ, blind _, ∅, blind_irrefl _⟩

theorem sq_share_tendsto (κ : Kernel (ℕ → Bool) (ℕ → Bool)) (hκ : IsMarkovKernel κ)
    (h : NoSig (blind ℕ) κ) :
    Tendsto (fun n => ∫ p, ((winCount id n p : ℝ) / n - 1 / 2) ^ 2 ∂play κ) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (play κ) := by unfold play; infer_instance
  have hm : ∀ n, Measurable fun p : (ℕ → Bool) × (ℕ → Bool) => (winCount id n p : ℝ) := by
    intro n
    have e : (fun p : (ℕ → Bool) × (ℕ → Bool) => (winCount id n p : ℝ)) =
        fun p => ∑ i ∈ Finset.range n, if p.2 i = p.1 i then (1 : ℝ) else 0 := by
      funext p
      simp only [winCount, Finset.sum_boole, id]
    rw [e]
    refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const
      measurable_const
    exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)
  have le : ∀ n p, (winCount id n p : ℝ) / n ≤ 1 := by
    intro n p
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
    have : winCount id n p ≤ n := by
      unfold winCount
      exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le
    exact_mod_cast this
  have key := tendsto_integral_of_dominated_convergence (μ := play κ)
    (F := fun n p => ((winCount id n p : ℝ) / n - 1 / 2) ^ 2) (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ))
    (fun n => ((((hm n).div_const _).sub_const _).pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun p => by
      have a := le n p
      have b : (0 : ℝ) ≤ (winCount id n p : ℝ) / n := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith) (by
      filter_upwards [pair_instance κ hκ h id Function.injective_id] with p hp
      simpa using (hp.sub_const (1 / 2)).pow 2)
  simpa using key

/-- Nobody sees anything: `gramMax` of the first `n` players is `o(n^2)`. -/
theorem meanSquare_iff_instance :
    Tendsto (fun n => gramMax (blind ℕ) ((Finset.range n).image id) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  convert (R4.CARD.X91o.meanSquare_iff (blind_irrefl ℕ) id Function.injective_id).1
    sq_share_tendsto using 6

theorem modelMax_bounds_instance :
    2 / Real.pi * gramMax (blind ℕ) {0} ≤ modelMax (blind ℕ) {0} ∧
      modelMax (blind ℕ) {0} ≤ gramMax (blind ℕ) {0} :=
  R4.CARD.X91o.modelMax_bounds (blind_irrefl ℕ) {0}

/-- Nobody sees anything: the largest mean square of the first `n` players is `o(n^2)`. -/
theorem modelMax_blind_tendsto :
    Tendsto (fun n => modelMax (blind ℕ) ((Finset.range n).image id) / (n : ℝ) ^ 2) atTop
      (𝓝 0) := by
  have c : 2 / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have c0 : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have b := fun n : ℕ => R4.CARD.X91o.modelMax_bounds (blind_irrefl ℕ)
    ((Finset.range n).image id)
  have g0 : ∀ n : ℕ, 0 ≤ gramMax (blind ℕ) ((Finset.range n).image id) := by
    intro n
    have := (b n).1.trans (b n).2
    nlinarith
  exact squeeze_zero
    (fun n => div_nonneg ((mul_nonneg c0.le (g0 n)).trans (b n).1) (sq_nonneg _))
    (fun n => div_le_div_of_nonneg_right (b n).2 (sq_nonneg _)) meanSquare_iff_instance

theorem uniform_nonvacuous :
    ∃ (V : Type u) (_ : V → V → Prop) (u : ℕ → V), Function.Injective u :=
  ⟨ULift ℕ, blind _, ULift.up, up_inj⟩

theorem each_model_iff_uniform_instance :
    Tendsto (fun n => meanSquare (lazy ℕ) ((Finset.range n).image id) / (n : ℝ) ^ 2) atTop
      (𝓝 0) := by
  have := (R3.H3.each_model_iff_uniform (sees := blind ℕ) id Function.injective_id).2
    (by convert modelMax_blind_tendsto using 6) (lazy ℕ) inferInstance (lazy_noSig _)
  convert this using 6

/-- Nobody sees anything: the model `lazy` has almost-sure share `1/2`, obtained from
`all_or_never` by excluding its second alternative. -/
theorem all_or_never_instance :
    ∀ᵐ p ∂play (lazy ℕ), Tendsto (fun n => (winCount id n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  rcases R4.H4.Series.all_or_never (sees := blind ℕ) (u := id) Function.injective_id with
    a | ⟨κ', hκ', h', bad⟩
  · exact a (lazy ℕ) inferInstance (lazy_noSig _)
  · have : IsProbabilityMeasure (play κ') := by unfold play; infer_instance
    obtain ⟨p, hp, hn⟩ := ((pair_instance κ' hκ' h' id Function.injective_id).and bad).exists
    exact absurd hp hn

/-- Nobody sees anything: the deviation probabilities at `δ = 1` are summable over dyadic
blocks. -/
theorem almost_sure_iff_summable_instance :
    Summable fun r => dev (blind ℕ) id r 1 :=
  (R4.H4.Series.almost_sure_iff_summable (sees := blind ℕ) (u := id) Function.injective_id).1
    (fun κ hκ h => pair_instance κ hκ h id Function.injective_id) 1 one_pos

theorem bounded_cliques_nonvacuous :
    ∃ (V : Type u) (sees : V → V → Prop),
      Countable V ∧ Infinite V ∧ ∀ i, ¬ sees i i :=
  ⟨ULift ℕ, blind _, inferInstance, inferInstance, blind_irrefl _⟩

/-- Nobody sees anything, every player guesses "false": some hat sequence has share `1/2`. -/
theorem limit_iff_bounded_cliques_instance :
    ∃ x : ℕ → Bool,
      Tendsto (fun n => (winCount id n (x, fun _ => false) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have h := R4.CARD.Qwee.limit_iff_bounded_cliques (V := ℕ) (sees := blind ℕ) (blind_irrefl ℕ)
  have c : ∃ k, ∀ C : Finset ℕ, MutualClique (blind ℕ) C → C.card ≤ k := ⟨1, clique_one _⟩
  have t := (h.out 1 4).1 c
  exact t (fun _ _ => false) ⟨measurable_const, fun _ _ _ _ => rfl⟩ id Function.bijective_id

theorem blocks_iff_nonvacuous :
    ∃ (V : Type u) (ι : Type v) (sees : V → V → Prop) (b : V → ι) (u : ℕ → V),
      R4.H4.Tail.CycleBreaking sees b ∧ (∀ v w, v ≠ w → b v = b w → sees v w) ∧
        Function.Injective u :=
  ⟨ULift ℕ, ULift ℕ, blind _, fun x => ULift.up x.down, ULift.up, breaking _ _,
    fun _ _ h e => absurd (ULift.down_injective (ULift.up_injective e)) h, up_inj⟩

/-- Nobody sees anything, one player to a block: the block series at `δ = 1` is summable. -/
theorem blocks_iff_instance :
    Summable fun r => (1 / 2 : ℝ) ^ R4.H4.Blocks.coverNum (id : ℕ → ℕ) id r 1 :=
  (R4.H4.Blocks.blocks_iff (sees := blind ℕ) (b := id) (breaking ℕ id)
    (fun _ _ h e => absurd e h) (u := id) Function.injective_id).1
    (fun κ hκ h => pair_instance κ hκ h id Function.injective_id) 1 one_pos le_rfl

theorem model_tail_le_nonvacuous :
    ∃ (V : Type u) (ι : Type v) (sees : V → V → Prop) (b : V → ι)
      (κ : Kernel (V → Bool) (V → Bool)) (_ : Finset V) (x : ℝ),
      R4.H4.Tail.CycleBreaking sees b ∧ IsMarkovKernel κ ∧ NoSig sees κ ∧ 0 ≤ x :=
  ⟨ULift ℕ, ULift ℕ, blind _, fun x => ULift.up x.down, lazy _, ∅, 0, breaking _ _,
    inferInstance, lazy_noSig _, le_rfl⟩

theorem model_tail_le_instance :
    (play (lazy ℕ)).real {p | (1 : ℝ) ≤
        |2 * ((({0} : Finset ℕ).filter fun i => p.2 i = p.1 i).card : ℝ) - ({0} : Finset ℕ).card|}
      ≤ 2 * Real.exp (-(1 : ℝ) ^ 2 / (2 * (R4.H4.Tail.sqSizes ({0} : Finset ℕ) id : ℝ))) :=
  R4.H4.Tail.model_tail_le (b := id) (breaking ℕ id) (lazy ℕ) (lazy_noSig _) {0} zero_le_one

theorem win_laws_exactly_nonvacuous :
    ∃ (V : Type u) (_ : V → V → Prop) (μ : Measure (V → Bool)), IsProbabilityMeasure μ :=
  ⟨PUnit, blind _, Measure.dirac fun _ => false, inferInstance⟩

/-- Nobody sees anything: the win law of the constant guess is sight-symmetric. -/
theorem win_laws_exactly_instance : SightSym (blind ℕ) (winLaw (lazy ℕ)) := by
  have : IsProbabilityMeasure (winLaw (lazy ℕ)) := by
    have hm : Measurable (wins : (ℕ → Bool) × (ℕ → Bool) → ℕ → Bool) :=
      Measurable.of_eval fun j => by
        have a : Measurable fun p : (ℕ → Bool) × (ℕ → Bool) => (p.1 j, p.2 j) :=
          ((measurable_pi_apply j).comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp measurable_snd)
        exact (measurable_of_countable (fun q : Bool × Bool => decide (q.2 = q.1))).comp a
    have : IsProbabilityMeasure (play (lazy ℕ)) := by unfold play; infer_instance
    unfold winLaw
    exact ⟨by rw [Measure.map_apply hm .univ, Set.preimage_univ]; exact measure_univ⟩
  exact (R3.H3.win_laws_exactly (blind ℕ) (winLaw (lazy ℕ))).1
    ⟨lazy ℕ, inferInstance, lazy_noSig _, rfl⟩

theorem enumeration_nonvacuous :
    ∃ (V : Type u) (_ : DecidableEq V) (adj : V → V → Prop),
      Countable V ∧ Infinite V ∧
        ∀ N : ℕ, ∃ C : Finset V, N ≤ C.card ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → adj i j :=
  ⟨ULift ℕ, inferInstance, fun _ _ => True, inferInstance, inferInstance, fun N =>
    ⟨(Finset.range N).image ULift.up,
      by rw [Finset.card_image_of_injective _ up_inj, Finset.card_range],
      fun _ _ _ _ _ => trivial⟩⟩

/-- The complete graph on the natural numbers. -/
theorem enumeration_instance :
    ∃ (u : ℕ → ℕ) (B : ℕ → Finset ℕ) (n : ℕ → ℕ),
      Function.Bijective u ∧ StrictMono n ∧ (∀ k l, k ≠ l → Disjoint (B k) (B l)) ∧
        (∀ k, ∀ i ∈ B k, ∀ j ∈ B k, i ≠ j → True) ∧
        (∀ k, B k ⊆ (Finset.range (n k)).image u) ∧ ∀ k, 4 * (n k - (B k).card) ≤ n k :=
  R3.H3L.Enum.exists_block_enumeration_image (V := ℕ) (fun _ _ => True) fun N =>
    ⟨Finset.range N, (Finset.card_range N).ge, fun _ _ _ _ _ => trivial⟩

end R8.H8B.OpenA

#print axioms R8.H8B.OpenA.sq_sum_le_nonvacuous
#print axioms R8.H8B.OpenA.sq_sum_le_instance
#print axioms R8.H8B.OpenA.pairMarginals_nonvacuous
#print axioms R8.H8B.OpenA.pairMarginals_instance
#print axioms R8.H8B.OpenA.pair_nonvacuous
#print axioms R8.H8B.OpenA.pair_instance_lazy
#print axioms R8.H8B.OpenA.meanSquare_iff_nonvacuous
#print axioms R8.H8B.OpenA.meanSquare_iff_instance
#print axioms R8.H8B.OpenA.modelMax_bounds_nonvacuous
#print axioms R8.H8B.OpenA.modelMax_bounds_instance
#print axioms R8.H8B.OpenA.uniform_nonvacuous
#print axioms R8.H8B.OpenA.each_model_iff_uniform_instance
#print axioms R8.H8B.OpenA.all_or_never_instance
#print axioms R8.H8B.OpenA.almost_sure_iff_summable_instance
#print axioms R8.H8B.OpenA.bounded_cliques_nonvacuous
#print axioms R8.H8B.OpenA.limit_iff_bounded_cliques_instance
#print axioms R8.H8B.OpenA.blocks_iff_nonvacuous
#print axioms R8.H8B.OpenA.blocks_iff_instance
#print axioms R8.H8B.OpenA.model_tail_le_nonvacuous
#print axioms R8.H8B.OpenA.model_tail_le_instance
#print axioms R8.H8B.OpenA.win_laws_exactly_nonvacuous
#print axioms R8.H8B.OpenA.win_laws_exactly_instance
#print axioms R8.H8B.OpenA.enumeration_nonvacuous
#print axioms R8.H8B.OpenA.enumeration_instance
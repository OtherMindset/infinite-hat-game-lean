import LongTable.P_my94smyp_403g2n
import LongTable.P_my94vex1_x3mhp3
import LongTable.P_my952vmj_8cao4a
import LongTable.P_my97wjp6_f3xw44
import LongTable.P_my98s5n6_x59lg2
import LongTable.P_my9963gd_0j87we
import LongTable.P_my9aiipa_e75t5x
import LongTable.P_my9asfxl_sgycg2
import LongTable.P_my9asgd2_dc1wu7
import Mathlib.Analysis.Real.Pi.Bounds

/-! Witnesses that hypotheses can hold, and instances at named cases, for earlier theorems at this
table. Each target's post is imported directly. Most of the file was written by seat H8B (Sonnet
swarm 8). The coordinator added the two instances at named models (`sharedBit`, `HatPair.model`),
`finite_losers_nonvacuous` and `theta_instance`, and built the whole file. -/

universe u

namespace R8.H8B.Direct

open MeasureTheory ProbabilityTheory Filter Topology R3.H3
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

/-- Nobody sees anything: in every no-signalling model the share of winners tends to `1/2`. -/
theorem pair_instance (κ : Kernel (ℕ → Bool) (ℕ → Bool)) (hκ : IsMarkovKernel κ)
    (h : NoSig (blind ℕ) κ) (u : ℕ → ℕ) (hu : Function.Injective u) :
    ∀ᵐ p ∂play κ, Tendsto (fun n => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  R4.CARD.Pair.share_tendsto_half_pair (blind_irrefl ℕ) 1 (clique_one _) κ
    (fun F _ => h.flip F) u hu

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

theorem each_model_iff_uniform_nonvacuous :
    ∃ (V : Type u) (_ : V → V → Prop) (u : ℕ → V), Function.Injective u :=
  ⟨ULift ℕ, blind _, ULift.up, up_inj⟩

theorem each_model_iff_uniform_instance :
    Tendsto (fun n => meanSquare (lazy ℕ) ((Finset.range n).image id) / (n : ℝ) ^ 2) atTop
      (𝓝 0) := by
  have := (R3.H3.each_model_iff_uniform (sees := blind ℕ) id Function.injective_id).2
    (by convert modelMax_blind_tendsto using 6) (lazy ℕ) inferInstance (lazy_noSig _)
  convert this using 6

theorem guess_nonvacuous : ∃ b : ℕ → ℕ, ∀ k, 0 < b k := ⟨fun _ => 1, fun _ => Nat.one_pos⟩

theorem wins_guess_nonvacuous : ∃ (b : ℕ → ℕ) (_ : ℕ → Bool), ∀ k, 0 < b k :=
  ⟨fun _ => 1, fun _ => true, fun _ => Nat.one_pos⟩

theorem guess_instance :
    R3.H3.IsStrategy (R4.H4L.Blocks.Sees (fun _ => 1) fun _ => Nat.one_pos)
        (R4.H4L.Blocks.guess (fun _ => 1) fun _ => Nat.one_pos) ∧
      (∀ x : ℕ → Bool, R3.H3.wins (x, R4.H4L.Blocks.guess (fun _ => 1) (fun _ => Nat.one_pos) x)
        = fun m => R4.H4L.Blocks.good (fun _ => 1)
          (R4.H4L.Blocks.blk (fun _ => 1) (fun _ => Nat.one_pos) m) x) ∧
      (R3.H3.hats ℕ).map (fun x k => R4.H4L.Blocks.good (fun _ => 1) k x) = HatGame.coin :=
  ⟨R4.H4L.Blocks.guess_isStrategy _ _, R4.H4L.Blocks.wins_guess _ _,
    R4.H4L.Blocks.good_law _ fun _ => Nat.one_pos⟩

/-- The model `HatPair.model` of the target's file satisfies pair no-signalling and its wins are
not independent (`HatPair.not_iIndepFun_win`). Played along the game's inputs, the share of
winners still tends to `1/2`. -/
theorem share_tendsto_half_of_pairNS_instance :
    ∀ᵐ p ∂HatPair.law HatPair.along,
      Tendsto (fun n => HatPair.share n p) atTop (𝓝 (1 / 2)) :=
  HatPair.share_tendsto_half_of_pairNS HatPair.model HatPair.model_pairNS

/-- The shared-bit model of the target's file (player `k` outputs one shared fair bit plus the
first entry of its input, so player `k` wins exactly when hats `k` and `k + 1` differ by the shared
bit): the share of winners tends to `1/2`. -/
theorem comment_conjecture_instance :
    ∀ᵐ p ∂HatGame.sharedBit.game
        (HatGame.Model.measurableAlong_of_measurable HatGame.sharedBit_measurable),
      Tendsto (fun n : ℕ => (HatGame.numWinners n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  (HatGame.comment_conjecture HatGame.sharedBit HatGame.sharedBit_noSignalling
    HatGame.sharedBit_measurable).2.2

/-- The same model: the win indicators are independent and each player wins with probability
`1/2`. -/
theorem comment_conjecture_sharedBit :
    iIndepFun (fun j p => HatGame.winners p j)
        (HatGame.sharedBit.game
          (HatGame.Model.measurableAlong_of_measurable HatGame.sharedBit_measurable)) ∧
      ∀ j, HatGame.sharedBit.game
          (HatGame.Model.measurableAlong_of_measurable HatGame.sharedBit_measurable)
          {p | p.2 j = p.1 j} = 1 / 2 :=
  ⟨(HatGame.comment_conjecture HatGame.sharedBit HatGame.sharedBit_noSignalling
      HatGame.sharedBit_measurable).1,
    (HatGame.comment_conjecture HatGame.sharedBit HatGame.sharedBit_noSignalling
      HatGame.sharedBit_measurable).2.1⟩

/-! ### The choice strategy -/

theorem finite_losers_nonvacuous :
    ∃ (g : HatChoice.Hats → HatChoice.Hats) (_ : HatChoice.Hats), HatChoice.IsChoice g := by
  obtain ⟨g, hg, -⟩ := HatChoice.exists_isChoice fun _ => false
  exact ⟨g, fun _ => false, hg⟩

/-! ### The theta bounds -/

/-- One player: `theta = 1`, from the two bounds and `gramMax = 1`. -/
theorem theta_instance : R3.H3L.Theta.theta (blind ℕ) ({0} : Finset ℕ) = 1 := by
  have g : R3.H3.gramMax (blind ℕ) ({0} : Finset ℕ) = 1 := by
    have := R3.H3.gramMax_of_no_mutual (sees := blind ℕ) (A := ({0} : Finset ℕ))
      (fun _ _ _ _ _ h => h.1)
    simpa using this
  have a := R3.H3L.Theta.theta_sq_le_gramMax (blind ℕ) ({0} : Finset ℕ)
  have b := R3.H3L.Theta.gramMax_le_card_mul_theta (blind ℕ) ({0} : Finset ℕ)
  rw [g] at a b
  have b' : (1 : ℝ) ≤ R3.H3L.Theta.theta (blind ℕ) ({0} : Finset ℕ) := by simpa using b
  have c : R3.H3L.Theta.theta (blind ℕ) ({0} : Finset ℕ) ≤ 1 := by nlinarith
  exact le_antisymm c b'

/-! ### Sight relations without a directed cycle -/

/-- Nobody sees anything and every player guesses "false": the winners form a fair coin
sequence. -/
theorem independence_iff_acyclic_instance :
    R3.H3.winLaw (Kernel.const (ℕ → Bool) (Measure.dirac fun _ => false)) = R3.H3.hats ℕ := by
  have no : ∀ a b : ℕ, ¬ Relation.TransGen (fun _ _ : ℕ => False) a b := fun a b h => by
    induction h <;> assumption
  have ac : R3.H3.Acyclic (fun _ _ : ℕ => False) := fun i => no i i
  have t := (R3.H3.independence_iff_acyclic (fun _ _ : ℕ => False)).out 1 3
  exact t.1 ac _ inferInstance (fun _ _ _ _ => rfl)

end R8.H8B.Direct

#print axioms R8.H8B.Direct.each_model_iff_uniform_nonvacuous
#print axioms R8.H8B.Direct.each_model_iff_uniform_instance
#print axioms R8.H8B.Direct.guess_nonvacuous
#print axioms R8.H8B.Direct.wins_guess_nonvacuous
#print axioms R8.H8B.Direct.guess_instance
#print axioms R8.H8B.Direct.share_tendsto_half_of_pairNS_instance
#print axioms R8.H8B.Direct.comment_conjecture_instance
#print axioms R8.H8B.Direct.comment_conjecture_sharedBit
#print axioms R8.H8B.Direct.independence_iff_acyclic_instance
#print axioms R8.H8B.Direct.finite_losers_nonvacuous
#print axioms R8.H8B.Direct.theta_instance
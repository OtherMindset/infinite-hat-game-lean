import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One-party no-signalling does not give the one-half bound in the infinite hat game

Players are `0, 1, 2, ...`. Player `j` wears hat `x j` and sees `(x (j+1), x (j+2), ...)`.
The model: `r` is a fair bit, `a 0 = r`, and `a k = r xor (first bit of y 0) xor (first bit of y (k-1))`
for `k ≥ 1`, where `y j` is the input of player `j`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace HatClaimB

/-! ## The game -/

/-- An input of one player: a sequence of hat colours. -/
abbrev Input := ℕ → Bool
/-- A joint input: one input for each player. -/
abbrev JointInput := ℕ → Input
/-- A joint output: one guess for each player. -/
abbrev Output := ℕ → Bool
/-- A colouring of all the hats. -/
abbrev Hats := ℕ → Bool

/-- The fair coin on `Bool`. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The hats are independent fair coins. -/
noncomputable def hatLaw : Measure Hats := Measure.infinitePi (fun _ => coin)

instance : IsProbabilityMeasure hatLaw := by unfold hatLaw; infer_instance

/-- The joint input of the game: player `j` receives `(x (j+1), x (j+2), ...)`. -/
def gameInput (x : Hats) : JointInput := fun j n => x (j + 1 + n)

lemma measurable_gameInput : Measurable gameInput :=
  Measurable.of_eval fun j => Measurable.of_eval fun n => measurable_pi_apply (j + 1 + n)

/-- The law of (hats, outputs) when a measurable model `κ` plays the game:
`P(dx, da) = hatLaw(dx) κ(gameInput x, da)`. -/
noncomputable def play (κ : Kernel JointInput Output) : Measure (Hats × Output) :=
  hatLaw ⊗ₘ (κ.comap gameInput measurable_gameInput)

/-- Player `k` wins if the guess `a k` is the colour `x k`. -/
def Wins (k : ℕ) (p : Hats × Output) : Prop := p.2 k = p.1 k

instance (k : ℕ) (p : Hats × Output) : Decidable (Wins k p) := by unfold Wins; infer_instance

/-- The share of winners among players `0, ..., n-1`. -/
noncomputable def share (n : ℕ) (p : Hats × Output) : ℝ :=
  (∑ k ∈ Finset.range n, if Wins k p then (1 : ℝ) else 0) / n

/-! ## Two no-signalling conditions -/

/-- One-party no-signalling: the law of the output of player `k` depends only on the input of
player `k`. -/
def OnePartyNS (κ : Kernel JointInput Output) : Prop :=
  ∀ (k : ℕ) (y y' : JointInput), y k = y' k →
    (κ y).map (fun a => a k) = (κ y').map (fun a => a k)

/-- Multi-party no-signalling (Def. 2.3, Eq. (1) of arXiv:2604.20756v2): for all joint inputs
`y, y'` the marginals on the set of players whose inputs agree are equal. -/
def MultiPartyNS (κ : Kernel JointInput Output) : Prop :=
  ∀ y y' : JointInput,
    (κ y).map (Set.domRestrict {j | y j = y' j}) = (κ y').map (Set.domRestrict {j | y j = y' j})

/-- No-signalling for tail sets along the inputs of the game: if two colourings give all players
`k ≥ j` the same inputs, then the joint law of the outputs of the players `k ≥ j` is the same. -/
def GameTailNS (κ : Kernel JointInput Output) : Prop :=
  ∀ (j : ℕ) (x x' : Hats), (∀ k, j ≤ k → gameInput x k = gameInput x' k) →
    (κ (gameInput x)).map (Set.domRestrict {k | j ≤ k}) =
      (κ (gameInput x')).map (Set.domRestrict {k | j ≤ k})

lemma measurable_restrict (S : Set ℕ) : Measurable (Set.domRestrict S : Output → S → Bool) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The multi-party condition implies the one-party condition. -/
theorem MultiPartyNS.onePartyNS {κ : Kernel JointInput Output} (h : MultiPartyNS κ) :
    OnePartyNS κ := by
  intro k y y' hk
  have h1 := congrArg (Measure.map (fun b : ({j | y j = y' j} : Set ℕ) → Bool => b ⟨k, hk⟩)) (h y y')
  rw [Measure.map_map (measurable_pi_apply _) (measurable_restrict _),
    Measure.map_map (measurable_pi_apply _) (measurable_restrict _)] at h1
  exact h1

/-- The multi-party condition is satisfiable: independent fair guesses satisfy it. -/
theorem multiPartyNS_fairGuesses :
    MultiPartyNS (Kernel.const JointInput (Measure.infinitePi (fun _ : ℕ => coin))) := by
  intro y y'
  simp only [Kernel.const_apply]

/-! ## The model -/

/-- The joint output, given the shared bit `r` and the joint input `y`. -/
def response (r : Bool) (y : JointInput) : Output
  | 0 => r
  | k + 1 => xor (xor r (y 0 0)) (y k 0)

lemma measurable_response (r : Bool) : Measurable (response r) := by
  refine Measurable.of_eval fun k => ?_
  cases k with
  | zero => exact measurable_const
  | succ k =>
    have h0 : Measurable fun y : JointInput => y 0 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply 0)
    have hk : Measurable fun y : JointInput => y k 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply k)
    exact (Measurable.of_discrete (f := fun q : Bool × Bool => xor (xor r q.1) q.2)).comp
      (h0.prodMk hk)

lemma coin_map_apply {β : Type*} [MeasurableSpace β] (f : Bool → β) {s : Set β}
    (hs : MeasurableSet s) :
    coin.map f s = 2⁻¹ * s.indicator 1 (f false) + 2⁻¹ * s.indicator 1 (f true) := by
  rw [Measure.map_apply measurable_from_top hs]
  simp [coin, Set.indicator]
  rfl

/-- The model as a kernel: at the joint input `y` it is the law of `response r y`,
`r` a fair bit. The second field is the proof that it depends measurably on `y`. -/
noncomputable def model : Kernel JointInput Output where
  toFun y := coin.map (fun r => response r y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [coin_map_apply _ hs]
    exact (((measurable_one.indicator hs).comp (measurable_response false)).const_mul _).add
      (((measurable_one.indicator hs).comp (measurable_response true)).const_mul _)

lemma model_apply (y : JointInput) : model y = coin.map (fun r => response r y) := rfl

/-- (1) The model is a Markov kernel. -/
instance model_isMarkovKernel : IsMarkovKernel model :=
  ⟨fun y => by
    rw [model_apply]; infer_instance⟩

lemma coin_map_xor (c : Bool) : coin.map (fun r => xor r c) = coin := by
  ext s hs
  rw [coin_map_apply _ hs]
  cases c
  · simp [coin, Set.indicator]
    rfl
  · rw [add_comm]
    simp [coin, Set.indicator]
    rfl

/-- (2) For every joint input, every single output of the model is a fair coin. -/
theorem model_marginal (y : JointInput) (k : ℕ) : (model y).map (fun a => a k) = coin := by
  rw [model_apply, Measure.map_map (measurable_pi_apply k) measurable_from_top]
  cases k with
  | zero =>
    have : ((fun a : Output => a 0) ∘ fun r => response r y) = id := rfl
    rw [this, Measure.map_id]
  | succ k =>
    have : ((fun a : Output => a (k + 1)) ∘ fun r => response r y)
        = fun r => xor r (xor (y 0 0) (y k 0)) := by
      funext r; simp [response]
    rw [this, coin_map_xor]

/-- (2') The model satisfies the one-party condition. -/
theorem model_onePartyNS : OnePartyNS model := fun k y y' _ => by
  rw [model_marginal, model_marginal]

/-! ## The game played by the model -/

lemma play_model_apply {E : Set (Hats × Output)} (hE : MeasurableSet E) :
    play model E = 2⁻¹ * hatLaw {x | (x, response false (gameInput x)) ∈ E}
      + 2⁻¹ * hatLaw {x | (x, response true (gameInput x)) ∈ E} := by
  have hm : ∀ b, MeasurableSet {x | (x, response b (gameInput x)) ∈ E} := fun b =>
    (measurable_id.prodMk ((measurable_response b).comp measurable_gameInput)) hE
  rw [play, Measure.compProd_apply hE]
  have : ∀ x, (model.comap gameInput measurable_gameInput) x (Prod.mk x ⁻¹' E)
      = 2⁻¹ * {x | (x, response false (gameInput x)) ∈ E}.indicator 1 x
        + 2⁻¹ * {x | (x, response true (gameInput x)) ∈ E}.indicator 1 x := by
    intro x
    rw [Kernel.comap_apply, model_apply, coin_map_apply _ (measurable_prodMk_left hE)]
    rfl
  simp only [this]
  rw [lintegral_add_left ((measurable_one.indicator (hm _)).const_mul _),
    lintegral_const_mul _ (measurable_one.indicator (hm _)),
    lintegral_const_mul _ (measurable_one.indicator (hm _)),
    lintegral_indicator_one (hm _), lintegral_indicator_one (hm _)]

/-- Each hat is a fair coin. -/
lemma hatLaw_eval (k : ℕ) (b : Bool) : hatLaw {x | x k = b} = 2⁻¹ := by
  have h : hatLaw.map (fun x => x k) = coin := Measure.infinitePi_map_eval (fun _ => coin) k
  have h2 := congrArg (fun m : Measure Bool => m {b}) h
  rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton b)] at h2
  have h3 : coin {b} = 2⁻¹ := by cases b <;> simp [coin]
  rw [h3] at h2
  exact h2

/-- If an event says "`r = x i`" for the model's shared bit `r`, it has probability 1/2. -/
lemma play_model_half {E : Set (Hats × Output)} (hE : MeasurableSet E) (i : ℕ)
    (h : ∀ x b, (x, response b (gameInput x)) ∈ E ↔ x i = b) : play model E = 2⁻¹ := by
  rw [play_model_apply hE]
  simp only [h, hatLaw_eval]
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

lemma play_model_half' {E : Set (Hats × Output)} (hE : MeasurableSet E) (i : ℕ)
    (h : ∀ x b, (x, response b (gameInput x)) ∈ E ↔ x i = !b) : play model E = 2⁻¹ := by
  rw [play_model_apply hE]
  simp only [h, hatLaw_eval]
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

lemma measurableSet_wins (k : ℕ) : MeasurableSet {p | Wins k p} :=
  measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd)
    ((measurable_pi_apply k).comp measurable_fst)

lemma measurable_share (n : ℕ) : Measurable (share n) :=
  (Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_wins k) measurable_const measurable_const).div_const _

lemma wins_zero_iff (x : Hats) (b : Bool) : Wins 0 (x, response b (gameInput x)) ↔ x 0 = b := by
  simp only [Wins, response]; exact eq_comm

lemma wins_succ_iff (k : ℕ) (x : Hats) (b : Bool) :
    Wins (k + 1) (x, response b (gameInput x)) ↔ x 1 = b := by
  simp only [Wins, response, gameInput, Nat.add_zero, Nat.zero_add]
  cases x 1 <;> cases x (k + 1) <;> cases b <;> decide

/-- (3a) Every player wins with probability 1/2. -/
theorem prob_player_wins (k : ℕ) : play model {p | Wins k p} = 2⁻¹ := by
  cases k with
  | zero => exact play_model_half (measurableSet_wins 0) 0 wins_zero_iff
  | succ k => exact play_model_half (measurableSet_wins _) 1 (wins_succ_iff k)

lemma all_win_iff (x : Hats) (b : Bool) :
    (∀ k, 1 ≤ k → Wins k (x, response b (gameInput x))) ↔ x 1 = b := by
  refine ⟨fun h => (wins_succ_iff 0 x b).1 (h 1 le_rfl), fun h k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (wins_succ_iff k x b).2 h

lemma all_lose_iff (x : Hats) (b : Bool) :
    (∀ k, 1 ≤ k → ¬ Wins k (x, response b (gameInput x))) ↔ x 1 = !b := by
  have e : x 1 = (!b) ↔ ¬ x 1 = b := by cases x 1 <;> cases b <;> decide
  rw [e]
  refine ⟨fun h h1 => h 1 le_rfl ((wins_succ_iff 0 x b).2 h1), fun h k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact fun h1 => h ((wins_succ_iff k x b).1 h1)

/-- (3b) With probability 1/2 all players `k ≥ 1` win. -/
theorem prob_all_win : play model {p | ∀ k, 1 ≤ k → Wins k p} = 2⁻¹ := by
  refine play_model_half ?_ 1 all_win_iff
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_wins k

/-- (3c) With probability 1/2 all players `k ≥ 1` lose. -/
theorem prob_all_lose : play model {p | ∀ k, 1 ≤ k → ¬ Wins k p} = 2⁻¹ := by
  refine play_model_half' ?_ 1 all_lose_iff
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (measurableSet_wins k).compl

/-- If all players `k ≥ 1` win, the share of winners tends to 1. -/
lemma share_tendsto_one {p : Hats × Output} (h : ∀ k, 1 ≤ k → Wins k p) :
    Tendsto (fun n => share n p) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  set c : ℝ := if Wins 0 p then 1 else 0
  have e : ∀ n : ℕ, share (n + 1) p = 1 + (c - 1) * (1 / ((n : ℝ) + 1)) := by
    intro n
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [share, Finset.sum_range_succ', Finset.sum_congr rfl
      (fun k _ => ite_eq_left (h (k + 1) (Nat.le_add_left 1 k)))]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    field_simp
    ring
  simp only [e]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c - 1) |>.const_add 1

/-- If all players `k ≥ 1` lose, the share of winners tends to 0. -/
lemma share_tendsto_zero {p : Hats × Output} (h : ∀ k, 1 ≤ k → ¬ Wins k p) :
    Tendsto (fun n => share n p) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  set c : ℝ := if Wins 0 p then 1 else 0
  have e : ∀ n : ℕ, share (n + 1) p = c * (1 / ((n : ℝ) + 1)) := by
    intro n
    rw [share, Finset.sum_range_succ', Finset.sum_congr rfl
      (fun k _ => ite_eq_right (h (k + 1) (Nat.le_add_left 1 k)))]
    simp only [Finset.sum_const_zero, zero_add]
    push_cast
    rw [mul_one_div]
  simp only [e]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c

lemma measurableSet_share_tendsto (c : ℝ) :
    MeasurableSet {p | Tendsto (fun n => share n p) atTop (𝓝 c)} :=
  measurableSet_tendsto (𝓝 c) measurable_share

/-- (3d) The share of winners tends to 1 with probability 1/2. -/
theorem prob_share_tendsto_one :
    play model {p | Tendsto (fun n => share n p) atTop (𝓝 1)} = 2⁻¹ := by
  refine play_model_half (measurableSet_share_tendsto 1) 1 fun x b => ?_
  refine ⟨fun h => by_contra fun hb => ?_, fun h => share_tendsto_one ((all_win_iff x b).2 h)⟩
  have hb' : x 1 = !b := by revert hb; cases x 1 <;> cases b <;> decide
  exact one_ne_zero (tendsto_nhds_unique h (share_tendsto_zero ((all_lose_iff x b).2 hb')))

/-- (3e) The share of winners tends to 0 with probability 1/2. -/
theorem prob_share_tendsto_zero :
    play model {p | Tendsto (fun n => share n p) atTop (𝓝 0)} = 2⁻¹ := by
  refine play_model_half' (measurableSet_share_tendsto 0) 1 fun x b => ?_
  refine ⟨fun h => by_contra fun hb => ?_, fun h => share_tendsto_zero ((all_lose_iff x b).2 h)⟩
  have hb' : x 1 = b := by revert hb; cases x 1 <;> cases b <;> decide
  exact zero_ne_one (tendsto_nhds_unique h (share_tendsto_one ((all_win_iff x b).2 hb')))

/-- (3f) The share of winners tends to 1/2 with probability 0. -/
theorem prob_share_tendsto_half :
    play model {p | Tendsto (fun n => share n p) atTop (𝓝 (1 / 2))} = 0 := by
  have key : ∀ b, {x : Hats | (x, response b (gameInput x)) ∈
      {p | Tendsto (fun n => share n p) atTop (𝓝 (1 / 2))}} = ∅ := by
    intro b
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    by_cases hb : x 1 = b
    · have := tendsto_nhds_unique hx (share_tendsto_one ((all_win_iff x b).2 hb))
      norm_num at this
    · have hb' : x 1 = !b := by revert hb; cases x 1 <;> cases b <;> decide
      have := tendsto_nhds_unique hx (share_tendsto_zero ((all_lose_iff x b).2 hb'))
      norm_num at this
  rw [play_model_apply (measurableSet_share_tendsto _), key, key]
  simp

/-! ## The multi-party condition fails -/

/-- (4) For every `k ≥ 2` there are two colourings of the hats that give the same input to every
player except player 0, and for which the joint law of the outputs of players 1 and `k` differs. -/
theorem model_pair_signals (k : ℕ) (hk : 2 ≤ k) :
    ∃ x x' : Hats, (∀ j, 1 ≤ j → gameInput x j = gameInput x' j) ∧
      (model (gameInput x)).map (fun a => (a 1, a k)) ≠
        (model (gameInput x')).map (fun a => (a 1, a k)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨fun _ => false, fun n => decide (n = 1), fun j hj => ?_, fun h => ?_⟩
  · funext n
    simp only [gameInput]
    exact (decide_eq_false (by omega)).symm
  · have hm : Measurable fun a : Output => (a 1, a (k + 2)) :=
      (measurable_pi_apply 1).prodMk (measurable_pi_apply (k + 2))
    have h2 := congrArg (fun m : Measure (Bool × Bool) => m {q | q.1 = q.2}) h
    rw [model_apply, model_apply, Measure.map_map hm measurable_from_top,
      Measure.map_map hm measurable_from_top, coin_map_apply _ (Set.toFinite _).measurableSet,
      coin_map_apply _ (Set.toFinite _).measurableSet] at h2
    simp [response, gameInput, Set.indicator, ENNReal.inv_two_add_inv_two] at h2

lemma pair_eq_of_restrict_eq {μ ν : Measure Output} {S : Set ℕ} {i k : ℕ} (hi : i ∈ S) (hk : k ∈ S)
    (h : μ.map (Set.domRestrict S) = ν.map (Set.domRestrict S)) :
    μ.map (fun a => (a i, a k)) = ν.map (fun a => (a i, a k)) := by
  have hr := measurable_restrict S
  have hp : Measurable fun b : S → Bool => (b ⟨i, hi⟩, b ⟨k, hk⟩) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have h1 := congrArg (Measure.map fun b : S → Bool => (b ⟨i, hi⟩, b ⟨k, hk⟩)) h
  rw [Measure.map_map hp hr, Measure.map_map hp hr] at h1
  exact h1

/-- (4') The model violates the multi-party condition. -/
theorem model_not_multiPartyNS : ¬ MultiPartyNS model := fun h => by
  obtain ⟨x, x', hx, hne⟩ := model_pair_signals 2 le_rfl
  exact hne (pair_eq_of_restrict_eq (hx 1 le_rfl) (hx 2 one_le_two) (h _ _))

/-- (4'') The model already violates no-signalling for tail sets along the inputs of the game. -/
theorem model_not_gameTailNS : ¬ GameTailNS model := fun h => by
  obtain ⟨x, x', hx, hne⟩ := model_pair_signals 2 le_rfl
  exact hne (pair_eq_of_restrict_eq (S := {k | 1 ≤ k}) (le_refl 1) (show 1 ≤ 2 from one_le_two) (h 1 x x' hx))

/-! ## Concrete instances -/

/-- Players 1 and 2 both win with probability 1/2; independent fair wins would give 1/4. -/
theorem prob_one_and_two_win : play model {p | Wins 1 p ∧ Wins 2 p} = 2⁻¹ :=
  play_model_half ((measurableSet_wins 1).inter (measurableSet_wins 2)) 1 fun x b =>
    (and_congr (wins_succ_iff 0 x b) (wins_succ_iff 1 x b)).trans and_self_iff

/-- With all inputs zero, player 3 outputs `true` with probability 1/2. -/
theorem marginal_instance :
    (model (fun _ _ => false)).map (fun a => a 3) {true} = 2⁻¹ := by
  rw [model_marginal]; simp [coin]

/-- Player 5 wins with probability 1/2. -/
theorem player_five_instance : play model {p | Wins 5 p} = 2⁻¹ := prob_player_wins 5

/-- Independent fair guesses satisfy the one-party condition. -/
theorem onePartyNS_fairGuesses :
    OnePartyNS (Kernel.const JointInput (Measure.infinitePi (fun _ : ℕ => coin))) :=
  multiPartyNS_fairGuesses.onePartyNS

/-! ## Summary -/

/-- One-party no-signalling and measurability do not give the one-half bound: there is a Markov
kernel satisfying the one-party condition for which the share of winners does not tend to 1/2
almost surely. -/
theorem onePartyNS_not_sufficient :
    ∃ κ : Kernel JointInput Output, IsMarkovKernel κ ∧ OnePartyNS κ ∧
      ¬ ∀ᵐ p ∂(play κ), Tendsto (fun n => share n p) atTop (𝓝 (1 / 2)) := by
  refine ⟨model, inferInstance, model_onePartyNS, fun h => ?_⟩
  have hp : IsProbabilityMeasure (play model) := by unfold play; infer_instance
  have h1 := (prob_compl_eq_zero_iff (measurableSet_share_tendsto (1 / 2))).1 h
  rw [prob_share_tendsto_half] at h1
  exact zero_ne_one h1

end HatClaimB

#print axioms HatClaimB.model_isMarkovKernel
#print axioms HatClaimB.model_marginal
#print axioms HatClaimB.model_onePartyNS
#print axioms HatClaimB.prob_player_wins
#print axioms HatClaimB.prob_all_win
#print axioms HatClaimB.prob_all_lose
#print axioms HatClaimB.prob_share_tendsto_one
#print axioms HatClaimB.prob_share_tendsto_zero
#print axioms HatClaimB.prob_share_tendsto_half
#print axioms HatClaimB.model_pair_signals
#print axioms HatClaimB.model_not_multiPartyNS
#print axioms HatClaimB.model_not_gameTailNS
#print axioms HatClaimB.MultiPartyNS.onePartyNS
#print axioms HatClaimB.multiPartyNS_fairGuesses
#print axioms HatClaimB.onePartyNS_not_sufficient
#print axioms HatClaimB.prob_one_and_two_win
#print axioms HatClaimB.marginal_instance
#print axioms HatClaimB.player_five_instance
#print axioms HatClaimB.onePartyNS_fairGuesses
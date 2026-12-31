import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.StrongLaw

/-!
# Pair no-signalling gives the one-half bound in the infinite hat game, not independence

Players are `0, 1, 2, ...`. Player `j` wears hat `x j` and sees `(x (j+1), x (j+2), ...)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace HatPair

/-! ## The game -/

abbrev Input := ℕ → Bool
abbrev JointInput := ℕ → Input
abbrev Output := ℕ → Bool
abbrev Hats := ℕ → Bool

/-- The fair coin on `Bool`. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- Independent fair coins indexed by `ℕ`: the law of the hats. -/
noncomputable def hatLaw : Measure Hats := Measure.infinitePi (fun _ => coin)

instance : IsProbabilityMeasure hatLaw := by unfold hatLaw; infer_instance

/-- Player `j` receives `(x (j+1), x (j+2), ...)`. -/
def gameInput (x : Hats) : JointInput := fun j n => x (j + 1 + n)

lemma measurable_gameInput : Measurable gameInput :=
  Measurable.of_eval fun j => Measurable.of_eval fun n => measurable_pi_apply (j + 1 + n)

/-- The law of (hats, outputs) for a kernel `η` from hat colourings to joint outputs. -/
noncomputable def law (η : Kernel Hats Output) : Measure (Hats × Output) := hatLaw ⊗ₘ η

instance (η : Kernel Hats Output) [IsMarkovKernel η] : IsProbabilityMeasure (law η) := by
  unfold law; infer_instance

/-- `win k p` is `true` when the guess of player `k` is the colour of hat `k`. -/
def win (k : ℕ) (p : Hats × Output) : Bool := decide (p.2 k = p.1 k)

/-- The score `s_k`: `1` if player `k` wins, `-1` otherwise. -/
def score (k : ℕ) (p : Hats × Output) : ℝ := if win k p then 1 else -1

/-- The share of winners among players `0, ..., n-1`. -/
noncomputable def share (n : ℕ) (p : Hats × Output) : ℝ :=
  (∑ k ∈ Finset.range n, if win k p then (1 : ℝ) else 0) / n

/-! ## Pair no-signalling -/

/-- Pair no-signalling, asked only along the inputs of the game: for `j < k`, two colourings that
agree on all hats after `j` give the same joint law of `(a j, a k)`. -/
def PairNSAlong (η : Kernel Hats Output) : Prop :=
  ∀ j k : ℕ, j < k → ∀ x x' : Hats, (∀ n, j < n → x n = x' n) →
    (η x).map (fun a => (a j, a k)) = (η x').map (fun a => (a j, a k))

/-- Pair no-signalling for a model on arbitrary joint inputs: the joint law of the outputs of two
players depends only on the inputs of these two players. -/
def PairNS (κ : Kernel JointInput Output) : Prop :=
  ∀ (j k : ℕ) (y y' : JointInput), y j = y' j → y k = y' k →
    (κ y).map (fun a => (a j, a k)) = (κ y').map (fun a => (a j, a k))

lemma PairNS.along {κ : Kernel JointInput Output} (h : PairNS κ) :
    PairNSAlong (κ.comap gameInput measurable_gameInput) := by
  intro j k hjk x x' hx
  rw [Kernel.comap_apply, Kernel.comap_apply]
  refine h j k _ _ ?_ ?_
  · funext n; exact hx _ (by omega)
  · funext n; exact hx _ (by omega)

/-! ## Changing one hat -/

/-- Change the colour of hat `j`. -/
def flip (j : ℕ) (x : Hats) : Hats := fun i => if i = j then !x i else x i

lemma measurePreserving_flip (j : ℕ) : MeasurePreserving (flip j) hatLaw hatLaw := by
  have hnot : coin.map not = coin := by
    have h : Measurable not := Measurable.of_discrete
    rw [coin, Measure.map_add _ _ h, Measure.map_smul, Measure.map_smul, Measure.map_dirac' h,
      Measure.map_dirac' h]
    · exact add_comm _ _
    all_goals exact h.aemeasurable
  have hf : ∀ i : ℕ, Measurable (fun b : Bool => if i = j then !b else b) :=
    fun _ => Measurable.of_discrete
  refine ⟨Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i), ?_⟩
  unfold hatLaw
  refine (Measure.infinitePi_map_pi _ hf).trans ?_
  congr 1
  funext i
  by_cases h : i = j
  · simpa [h] using hnot
  · simp [h]

/-! ## Events -/

lemma measurable_win (k : ℕ) : Measurable (win k) := by
  refine measurable_to_bool ?_
  have : win k ⁻¹' {true} = {p | p.2 k = p.1 k} := by
    ext p; simp [win]
  rw [this]
  exact measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd)
    ((measurable_pi_apply k).comp measurable_fst)

/-- An event on two outputs has the same probability at two colourings that agree after `j`. -/
lemma pair_event {η : Kernel Hats Output} (h : PairNSAlong η) {j k : ℕ} (hjk : j < k)
    {x x' : Hats} (hx : ∀ n, j < n → x n = x' n) (S : Set (Bool × Bool)) :
    η x {a | (a j, a k) ∈ S} = η x' {a | (a j, a k) ∈ S} := by
  have hm : Measurable fun a : Output => (a j, a k) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  have h1 := congrArg (fun m : Measure (Bool × Bool) => m S) (h j k hjk x x' hx)
  simp only [Measure.map_apply hm (Set.toFinite S).measurableSet] at h1
  exact h1

/-- If changing hat `j` carries the sections of `A` to those of `B`, then `A` and `B` have the
same probability. -/
lemma law_eq_of_flip (η : Kernel Hats Output) [IsMarkovKernel η] (j : ℕ)
    {A B : Set (Hats × Output)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ x, η (flip j x) (Prod.mk (flip j x) ⁻¹' A) = η x (Prod.mk x ⁻¹' B)) :
    law η A = law η B := by
  unfold law
  rw [Measure.compProd_apply hA, Measure.compProd_apply hB,
    ← (measurePreserving_flip j).lintegral_comp (Kernel.measurable_kernel_prodMk_left hA)]
  exact lintegral_congr h

lemma half_of_eq_of_add {a b r : ℝ≥0∞} (h : a = b) (hs : a + b = r) : a = 2⁻¹ * r := by
  rw [← hs, ← h, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

lemma split (μ : Measure (Hats × Output)) (j : ℕ) (b : Bool) {E : Set (Hats × Output)} :
    μ (win j ⁻¹' {b} ∩ E) + μ (win j ⁻¹' {!b} ∩ E) = μ E := by
  have h : win j ⁻¹' {!b} ∩ E = E \ win j ⁻¹' {b} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff]
    cases win j p <;> cases b <;> simp
  rw [h, Set.inter_comm]
  exact measure_inter_add_sdiff E (measurable_win j (measurableSet_singleton b))

/-! ## Single players and pairs -/

/-- Every player wins with probability 1/2 (and loses with probability 1/2). -/
theorem prob_win (η : Kernel Hats Output) [IsMarkovKernel η] (h : PairNSAlong η)
    (k : ℕ) (c : Bool) : law η (win k ⁻¹' {c}) = 2⁻¹ := by
  have hm : ∀ c, MeasurableSet (win k ⁻¹' {c}) :=
    fun c => measurable_win k (measurableSet_singleton c)
  have e : law η (win k ⁻¹' {c}) = law η (win k ⁻¹' {!c}) := by
    refine law_eq_of_flip η k (hm c) (hm _) fun x => ?_
    have h1 : Prod.mk (flip k x) ⁻¹' (win k ⁻¹' {c})
        = {a : Output | (a k, a (k + 1)) ∈ {q | decide (q.1 = !x k) = c}} := by
      ext a; simp [win, flip]
    have h2 : Prod.mk x ⁻¹' (win k ⁻¹' {!c})
        = {a : Output | (a k, a (k + 1)) ∈ {q | decide (q.1 = !x k) = c}} := by
      ext a
      change decide (a k = x k) = !c ↔ decide (a k = !x k) = c
      cases a k <;> cases x k <;> cases c <;> decide
    rw [h1, h2]
    refine pair_event h (Nat.lt_succ_self k) (fun n hn => ?_) _
    simp [flip, Nat.ne_of_gt hn]
  have hs := split (law η) k c (E := Set.univ)
  simp only [Set.inter_univ, measure_univ] at hs
  simpa using half_of_eq_of_add e hs

/-- For two different players every win/lose pattern has probability 1/4. -/
theorem prob_pair (η : Kernel Hats Output) [IsMarkovKernel η] (h : PairNSAlong η)
    {j k : ℕ} (hjk : j < k) (b c : Bool) :
    law η (win j ⁻¹' {b} ∩ win k ⁻¹' {c}) = 2⁻¹ * 2⁻¹ := by
  have hm : ∀ b, MeasurableSet (win j ⁻¹' {b} ∩ win k ⁻¹' {c}) := fun b =>
    (measurable_win j (measurableSet_singleton b)).inter
      (measurable_win k (measurableSet_singleton c))
  have e : law η (win j ⁻¹' {b} ∩ win k ⁻¹' {c}) = law η (win j ⁻¹' {!b} ∩ win k ⁻¹' {c}) := by
    refine law_eq_of_flip η j (hm b) (hm _) fun x => ?_
    have hk : flip j x k = x k := by simp [flip, Nat.ne_of_gt hjk]
    have hj : flip j x j = !x j := by simp [flip]
    have h1 : Prod.mk (flip j x) ⁻¹' (win j ⁻¹' {b} ∩ win k ⁻¹' {c})
        = {a : Output | (a j, a k) ∈ {q | decide (q.1 = !x j) = b ∧ decide (q.2 = x k) = c}} := by
      ext a
      change (decide (a j = flip j x j) = b ∧ decide (a k = flip j x k) = c) ↔ _
      rw [hj, hk]; rfl
    have h2 : Prod.mk x ⁻¹' (win j ⁻¹' {!b} ∩ win k ⁻¹' {c})
        = {a : Output | (a j, a k) ∈ {q | decide (q.1 = !x j) = b ∧ decide (q.2 = x k) = c}} := by
      ext a
      change (decide (a j = x j) = !b ∧ decide (a k = x k) = c) ↔
        (decide (a j = !x j) = b ∧ decide (a k = x k) = c)
      refine and_congr_left' ?_
      cases a j <;> cases x j <;> cases b <;> decide
    rw [h1, h2]
    refine pair_event h hjk (fun n hn => ?_) _
    simp [flip, Nat.ne_of_gt hn]
  have hs := split (law η) j b (E := win k ⁻¹' {c})
  rw [prob_win η h] at hs
  exact half_of_eq_of_add e hs

/-! ## Pairwise independence and the strong law -/

lemma map_win (η : Kernel Hats Output) [IsMarkovKernel η] (h : PairNSAlong η) (k : ℕ) :
    (law η).map (win k) = coin := by
  refine Measure.ext_of_singleton fun c => ?_
  rw [Measure.map_apply (measurable_win k) (measurableSet_singleton c), prob_win η h]
  cases c <;> simp [coin]

/-- The win indicators of two different players are independent. -/
theorem indepFun_win (η : Kernel Hats Output) [IsMarkovKernel η] (h : PairNSAlong η)
    {j k : ℕ} (hjk : j ≠ k) : IndepFun (win j) (win k) (law η) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (by omega)).symm
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_win j).aemeasurable
    (measurable_win k).aemeasurable, map_win η h, map_win η h]
  refine Measure.ext_of_singleton fun ⟨b, c⟩ => ?_
  rw [Measure.map_apply ((measurable_win j).prodMk (measurable_win k))
    (measurableSet_singleton _), ← Set.singleton_prod_singleton, Measure.prod_prod,
    Set.mk_preimage_prod, prob_pair η h hlt]
  have hc : ∀ d : Bool, coin {d} = 2⁻¹ := fun d => by cases d <;> simp [coin]
  rw [hc, hc]

/-- The scores are pairwise independent. -/
theorem pairwise_indep_score (η : Kernel Hats Output) [IsMarkovKernel η] (h : PairNSAlong η) :
    Pairwise (Function.onFun (fun f g => IndepFun f g (law η)) score) := by
  intro j k hjk
  exact (indepFun_win η h hjk).comp (φ := fun b => if b then (1 : ℝ) else -1)
    (ψ := fun b => if b then (1 : ℝ) else -1) Measurable.of_discrete Measurable.of_discrete

lemma measurable_score (k : ℕ) : Measurable (score k) :=
  (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp (measurable_win k)

lemma map_score (η : Kernel Hats Output) [IsMarkovKernel η] (h : PairNSAlong η) (k : ℕ) :
    (law η).map (score k) = coin.map (fun b => if b then (1 : ℝ) else -1) := by
  rw [← map_win η h k, Measure.map_map Measurable.of_discrete (measurable_win k)]
  rfl

/-- Each score has mean zero. -/
theorem integral_score (η : Kernel Hats Output) [IsMarkovKernel η] (h : PairNSAlong η) (k : ℕ) :
    ∫ p, score k p ∂(law η) = 0 := by
  have h1 := integral_map (μ := law η) (measurable_win k).aemeasurable
    (f := fun b : Bool => if b then (1 : ℝ) else -1)
    (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else -1)).aestronglyMeasurable
  rw [map_win η h] at h1
  unfold score
  rw [← h1, integral_fintype .of_finite, Fintype.sum_bool]
  have hc : ∀ d : Bool, coin.real {d} = 2⁻¹ := fun d => by
    cases d <;> simp [coin, Measure.real]
  simp [hc]

/-- Strong law: `(s_0 + ... + s_{n-1}) / n → 0` almost surely. -/
theorem score_average_tendsto_zero (η : Kernel Hats Output) [IsMarkovKernel η]
    (h : PairNSAlong η) :
    ∀ᵐ p ∂(law η), Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, score k p) / n) atTop (𝓝 0) := by
  have hint : Integrable (score 0) (law η) := by
    refine .of_bound (measurable_score 0).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    unfold score; split_ifs <;> simp
  have hident : ∀ i, IdentDistrib (score i) (score 0) (law η) (law η) := fun i =>
    ⟨(measurable_score i).aemeasurable, (measurable_score 0).aemeasurable,
      by rw [map_score η h, map_score η h]⟩
  have := strong_law_ae_real score hint (pairwise_indep_score η h) hident
  rwa [integral_score η h] at this

/-- **The one-half bound from pair no-signalling.** The share of winners tends to 1/2 almost
surely. -/
theorem share_tendsto_half (η : Kernel Hats Output) [IsMarkovKernel η] (h : PairNSAlong η) :
    ∀ᵐ p ∂(law η), Tendsto (fun n => share n p) atTop (𝓝 (1 / 2)) := by
  filter_upwards [score_average_tendsto_zero η h] with p hp
  have h2 := (hp.add_const 1).div_const 2
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have e : ∀ k, (if win k p then (1 : ℝ) else 0) = (score k p + 1) / 2 := by
    intro k; unfold score; split_ifs <;> norm_num
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [share, e, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp

/-- The same for a model on joint inputs, played along the inputs of the game. -/
theorem share_tendsto_half_of_pairNS (κ : Kernel JointInput Output) [IsMarkovKernel κ]
    (h : PairNS κ) : ∀ᵐ p ∂(law (κ.comap gameInput measurable_gameInput)),
      Tendsto (fun n => share n p) atTop (𝓝 (1 / 2)) :=
  share_tendsto_half _ h.along

/-! ## A model with pair no-signalling and dependent scores -/

/-- The parity `x_1 + x_2 + x_3`, read from the input of player 0. -/
def par (y : JointInput) : Bool := xor (xor (y 0 0) (y 0 1)) (y 0 2)

/-- `w` is a sequence of fair bits; players other than 3 output their own bit, and player 3
outputs `w 1 xor w 2 xor par y`. -/
def response (w : Output) (y : JointInput) : Output :=
  fun k => if k = 3 then xor (xor (w 1) (w 2)) (par y) else w k

lemma measurable_response : Measurable fun q : JointInput × Output => response q.2 q.1 := by
  refine Measurable.of_eval fun k => ?_
  have hw : ∀ i, Measurable fun q : JointInput × Output => q.2 i :=
    fun i => (measurable_pi_apply i).comp measurable_snd
  have hy : ∀ i, Measurable fun q : JointInput × Output => q.1 0 i := fun i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply 0).comp measurable_fst)
  unfold response par
  split_ifs
  · have hx : Measurable fun q : Bool × Bool => xor q.1 q.2 := Measurable.of_discrete
    exact hx.comp ((hx.comp ((hw 1).prodMk (hw 2))).prodMk
      (hx.comp ((hx.comp ((hy 0).prodMk (hy 1))).prodMk (hy 2))))
  · exact hw k

lemma measurable_response_left (y : JointInput) : Measurable fun w => response w y :=
  measurable_response.comp measurable_prodMk_left

/-- The separating model. -/
noncomputable def model : Kernel JointInput Output where
  toFun y := hatLaw.map (fun w => response w y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.map_apply (measurable_response_left _) hs]
    exact measurable_measure_prodMk_left (measurable_response hs)

lemma model_apply (y : JointInput) : model y = hatLaw.map (fun w => response w y) := rfl

instance : IsMarkovKernel model :=
  ⟨fun y => by
    rw [model_apply]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_response_left y).aemeasurable).2
      inferInstance⟩

/-- The joint law of any two outputs does not depend on the inputs at all. -/
lemma model_pair_const (i k : ℕ) (y y' : JointInput) :
    (model y).map (fun a => (a i, a k)) = (model y').map (fun a => (a i, a k)) := by
  have hm : Measurable fun a : Output => (a i, a k) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  rw [model_apply, model_apply, Measure.map_map hm (measurable_response_left _),
    Measure.map_map hm (measurable_response_left _)]
  by_cases h3 : i = 3 ∨ k = 3
  swap
  · rw [not_or] at h3
    congr 1; funext w; simp [response, h3.1, h3.2]
  by_cases hp : par y = par y'
  · congr 1; funext w; simp [response, hp]
  set m : ℕ := if i = 1 ∨ k = 1 then 2 else 1 with hmdef
  have hm12 : m = 1 ∨ m = 2 := by rw [hmdef]; split_ifs <;> simp
  have hik : i ≠ m ∧ k ≠ m := by rw [hmdef]; split_ifs <;> omega
  have hp' : par y' = !par y := by revert hp; cases par y <;> cases par y' <;> simp
  have key : ((fun a : Output => (a i, a k)) ∘ fun w => response w y')
      = ((fun a : Output => (a i, a k)) ∘ fun w => response w y) ∘ flip m := by
    funext w
    have coord : ∀ n, n ≠ m → response w y' n = response (flip m w) y n := by
      intro n hn
      by_cases h : n = 3
      · subst h
        simp only [response, ite_true, hp', flip]
        rcases hm12 with h1 | h1 <;> rw [h1] <;>
          cases w 1 <;> cases w 2 <;> cases par y <;> rfl
      · simp [response, h, flip, hn]
    exact Prod.ext (coord i hik.1) (coord k hik.2)
  rw [key, ← Measure.map_map (hm.comp (measurable_response_left y))
    (measurePreserving_flip m).measurable, (measurePreserving_flip m).map_eq]

/-- The separating model satisfies pair no-signalling on all joint inputs. -/
theorem model_pairNS : PairNS model := fun i k y y' _ _ => model_pair_const i k y y'

/-- Non-vacuity: a Markov kernel with pair no-signalling exists. -/
theorem exists_pairNS : ∃ κ : Kernel JointInput Output, IsMarkovKernel κ ∧ PairNS κ :=
  ⟨model, inferInstance, model_pairNS⟩

/-- The model played along the inputs of the game. -/
noncomputable def along : Kernel Hats Output := model.comap gameInput measurable_gameInput

instance : IsMarkovKernel along := by unfold along; infer_instance

/-- Player 3 wins exactly when players 1 and 2 both win or both lose. -/
lemma win_three (x w : Hats) :
    win 3 (x, response w (gameInput x)) =
      (win 1 (x, response w (gameInput x)) == win 2 (x, response w (gameInput x))) := by
  simp only [win, response, par, gameInput, ite_true, Nat.reduceEqDiff, ite_false, Nat.reduceAdd]
  cases w 1 <;> cases w 2 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

lemma law_along_apply {E : Set (Hats × Output)} (hE : MeasurableSet E) :
    law along E = ∫⁻ x, hatLaw {w | (x, response w (gameInput x)) ∈ E} ∂hatLaw := by
  rw [law, Measure.compProd_apply hE]
  refine lintegral_congr fun x => ?_
  rw [along, Kernel.comap_apply, model_apply,
    Measure.map_apply (measurable_response_left _) (measurable_prodMk_left hE)]
  rfl

lemma measurableSet_parity : MeasurableSet {p | score 1 p * score 2 p * score 3 p = 1} :=
  (((measurable_score 1).mul (measurable_score 2)).mul (measurable_score 3))
    (measurableSet_singleton 1)

/-- With probability 1 the product `s_1 s_2 s_3` equals `1`. -/
theorem prob_parity : law along {p | score 1 p * score 2 p * score 3 p = 1} = 1 := by
  rw [law_along_apply measurableSet_parity]
  have : ∀ x, {w | (x, response w (gameInput x)) ∈
      {p | score 1 p * score 2 p * score 3 p = 1}} = Set.univ := by
    intro x
    refine Set.eq_univ_of_forall fun w => ?_
    change score 1 _ * score 2 _ * score 3 _ = 1
    unfold score
    rw [win_three]
    cases win 1 (x, response w (gameInput x)) <;> cases win 2 (x, response w (gameInput x)) <;>
      norm_num
  simp only [this, measure_univ, lintegral_const, mul_one]

/-- The win indicators of the separating model are not mutually independent. -/
theorem not_iIndepFun_win : ¬ iIndepFun win (law along) := by
  intro h
  let t : ℕ → Set Bool := fun i => if i = 3 then {false} else {true}
  have h1 := h.measure_inter_preimage_eq_mul {1, 2, 3} (sets := t)
    (fun _ _ => MeasurableSet.of_discrete)
  have h0 : law along (⋂ i ∈ ({1, 2, 3} : Finset ℕ), win i ⁻¹' t i) = 0 := by
    rw [law_along_apply (Finset.measurableSet_biInter _ fun i _ =>
      measurable_win i MeasurableSet.of_discrete)]
    have : ∀ x, {w | (x, response w (gameInput x)) ∈
        ⋂ i ∈ ({1, 2, 3} : Finset ℕ), win i ⁻¹' t i} = ∅ := by
      intro x
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      simp [t] at hw
      rw [win_three, hw.1, hw.2.1] at hw
      exact Bool.noConfusion hw.2.2
    simp only [this, measure_empty, lintegral_zero]
  rw [h0] at h1
  have hne : ∀ i, law along (win i ⁻¹' t i) ≠ 0 := fun i => by
    have ht : ∃ c, t i = {c} := by
      by_cases hi : i = 3
      · exact ⟨false, by simp [t, hi]⟩
      · exact ⟨true, by simp [t, hi]⟩
    obtain ⟨c, hc⟩ := ht
    rw [hc, prob_win along model_pairNS.along]
    simp
  exact Finset.prod_ne_zero_iff.2 (fun i _ => hne i) h1.symm

/-! ## Concrete values -/

/-- Players 1 and 2 both win with probability 1/4. -/
theorem prob_one_two : law along (win 1 ⁻¹' {true} ∩ win 2 ⁻¹' {true}) = 2⁻¹ * 2⁻¹ :=
  prob_pair along model_pairNS.along (by norm_num) true true

/-- Players 1, 2 and 3 all win with probability 1/4 (independent players would give 1/8). -/
theorem prob_one_two_three :
    law along (win 1 ⁻¹' {true} ∩ win 2 ⁻¹' {true} ∩ win 3 ⁻¹' {true}) = 2⁻¹ * 2⁻¹ := by
  rw [← prob_one_two]
  have hm : ∀ i, MeasurableSet (win i ⁻¹' {true}) :=
    fun i => measurable_win i (measurableSet_singleton true)
  rw [law_along_apply (((hm 1).inter (hm 2)).inter (hm 3)), law_along_apply ((hm 1).inter (hm 2))]
  refine lintegral_congr fun x => ?_
  congr 1
  ext w
  change ((win 1 _ = true ∧ win 2 _ = true) ∧ win 3 _ = true) ↔ (win 1 _ = true ∧ win 2 _ = true)
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [win_three, h.1, h.2]
  rfl

/-- The separating model also has share of winners tending to 1/2 almost surely. -/
theorem model_share_tendsto_half :
    ∀ᵐ p ∂(law along), Tendsto (fun n => share n p) atTop (𝓝 (1 / 2)) :=
  share_tendsto_half along model_pairNS.along

end HatPair

#print axioms HatPair.prob_win
#print axioms HatPair.prob_pair
#print axioms HatPair.indepFun_win
#print axioms HatPair.pairwise_indep_score
#print axioms HatPair.integral_score
#print axioms HatPair.score_average_tendsto_zero
#print axioms HatPair.share_tendsto_half
#print axioms HatPair.share_tendsto_half_of_pairNS
#print axioms HatPair.model_pairNS
#print axioms HatPair.exists_pairNS
#print axioms HatPair.prob_parity
#print axioms HatPair.not_iIndepFun_win
#print axioms HatPair.prob_one_two
#print axioms HatPair.prob_one_two_three
#print axioms HatPair.model_share_tendsto_half
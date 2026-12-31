import LongTable.P_my98v0hb_fneleb
import LongTable.P_my9am6z0_oj8ds9
import LongTable.P_my9an5ml_m8dn3s
import LongTable.P_my9b4aam_kzj3in
import LongTable.P_my9b5uk8_4hy5v6
import LongTable.P_my98s0ws_a7ofvi
import LongTable.P_my94u9qo_ii6b3o
import LongTable.P_my957qjt_zydymg

/-! Witnesses that hypotheses can hold, and instances at concrete cases, for earlier theorems at
this table. The definitions used in the statements come from the imported posts. -/

universe u

namespace R8.H8B.OpenB

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

/-! ### Gaussian sign identities -/

theorem gauss_sq_nonvacuous :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : MeasurableSpace E) (_ : E), FiniteDimensional ℝ E ∧ BorelSpace E :=
  ⟨EuclideanSpace ℝ (ULift (Fin 1)), inferInstance, inferInstance, inferInstance, 0,
    inferInstance, inferInstance⟩

theorem gauss_hyperplane_nonvacuous :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : MeasurableSpace E) (v : E), FiniteDimensional ℝ E ∧ BorelSpace E ∧ v ≠ 0 := by
  refine ⟨EuclideanSpace ℝ (ULift (Fin 1)), inferInstance, inferInstance, inferInstance,
    EuclideanSpace.single ⟨0⟩ 1, inferInstance, inferInstance, ?_⟩
  intro h
  have := congrArg norm h
  simp at this

theorem gauss_sign_mul_nonvacuous :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : MeasurableSpace E) (v _ : E), FiniteDimensional ℝ E ∧ BorelSpace E ∧ ‖v‖ = 1 :=
  ⟨EuclideanSpace ℝ (ULift (Fin 1)), inferInstance, inferInstance, inferInstance,
    EuclideanSpace.single ⟨0⟩ 1, 0, inferInstance, inferInstance, by simp⟩

/-- On the real line a standard Gaussian has second moment `1`. -/
theorem gauss_sq_instance :
    ∫ g : ℝ, inner ℝ (1 : ℝ) g ^ 2 ∂stdGaussian ℝ = 1 := by
  rw [R3.H3L.Gauss.gauss_sq (1 : ℝ)]
  simp

theorem gauss_hyperplane_instance : stdGaussian ℝ {g : ℝ | inner ℝ (1 : ℝ) g = 0} = 0 :=
  R3.H3L.Gauss.gauss_hyperplane (1 : ℝ) one_ne_zero

/-- On the real line: the mean of `sign g * g` is `sqrt (2 / π)`. -/
theorem gauss_sign_mul_instance :
    ∫ g : ℝ, (if 0 < inner ℝ (1 : ℝ) g then (1 : ℝ) else -1) * inner ℝ (1 : ℝ) g
      ∂stdGaussian ℝ = √(2 / Real.pi) := by
  rw [R3.H3L.Gauss.gauss_sign_mul (1 : ℝ) 1 (by simp)]
  simp

/-! ### Block families -/

theorem blocks_bounded_nonvacuous :
    ∃ (b : ℕ → ℕ) (B : ℕ), (∀ k, 0 < b k) ∧ ∀ k, b k ≤ B :=
  ⟨fun _ => 1, 1, fun _ => Nat.one_pos, fun _ => le_rfl⟩

theorem blocks_polynomial_nonvacuous :
    ∃ (b : ℕ → ℕ) (p c₁ c₂ : ℝ), (∀ k, 0 < b k) ∧ 0 ≤ p ∧ 0 < c₁ ∧
      (∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ p ≤ b k) ∧ ∀ k : ℕ, (b k : ℝ) ≤ c₂ * ((k : ℝ) + 1) ^ p :=
  ⟨fun _ => 1, 0, 1, 1, fun _ => Nat.one_pos, le_rfl, one_pos, fun _ => by simp, fun _ => by simp⟩

theorem one_blocks_summable (c : ℝ) (hc : 0 < c) :
    Summable fun K => Real.exp (-c * (R4.H4L.Blocks.start (fun _ => 1) K : ℝ) ^ 2
      / ∑ _k ∈ Finset.range K, (((fun _ : ℕ => 1) 0 : ℕ) : ℝ) ^ 2) := by
  have e : (fun K => Real.exp (-c * (R4.H4L.Blocks.start (fun _ => 1) K : ℝ) ^ 2
      / ∑ _k ∈ Finset.range K, (((fun _ : ℕ => 1) 0 : ℕ) : ℝ) ^ 2))
      = fun K : ℕ => Real.exp (K * (-c)) := by
    funext K
    have s : R4.H4L.Blocks.start (fun _ => 1) K = K := by simp [R4.H4L.Blocks.start]
    rw [s]
    rcases eq_or_ne (K : ℝ) 0 with h | h
    · simp [h]
    · congr 1
      simp
      field_simp
  rw [e]
  exact Real.summable_exp_nat_mul_iff.2 (by linarith)

theorem blocks_summable_nonvacuous :
    ∃ b : ℕ → ℕ, (∀ k, 0 < b k) ∧ ∀ c : ℝ, 0 < c → Summable fun K =>
      Real.exp (-c * (R4.H4L.Blocks.start b K : ℝ) ^ 2 / ∑ k ∈ Finset.range K, (b k : ℝ) ^ 2) :=
  ⟨fun _ => 1, fun _ => Nat.one_pos, one_blocks_summable⟩

/-- Blocks of one player each: the share of winners tends to `1/2`. -/
theorem blocks_summable_instance :
    ∀ᵐ x ∂R3.H3.hats ℕ, Tendsto
      (R4.H4L.Blocks.share (fun _ => 1) (fun _ => Nat.one_pos) x) atTop (𝓝 (1 / 2)) :=
  R4.H4L.Blocks.share_tendsto_half_of_summable _ _ one_blocks_summable

theorem blocks_polynomial_instance :
    ∀ᵐ x ∂R3.H3.hats ℕ, Tendsto
      (R4.H4L.Blocks.share (fun _ => 1) (fun _ => Nat.one_pos) x) atTop (𝓝 (1 / 2)) :=
  R4.H4L.Blocks.share_tendsto_half_of_polynomial _ _ 0 1 1 le_rfl one_pos (fun _ => by simp)
    (fun _ => by simp)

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

theorem no_limit_of_fraction_nonvacuous :
    ∃ (b : ℕ → ℕ) (c : ℝ), (∀ k, 0 < b k) ∧ 0 < c ∧
      ∃ᶠ k in atTop, c * (R4.H4L.Blocks.start b (k + 1) : ℝ) ≤ b k := by
  refine ⟨fun k => 2 ^ k, 1 / 4, fun k => by positivity, by norm_num,
    Eventually.frequently (Eventually.of_forall fun k => ?_)⟩
  have s : ∀ n : ℕ, R4.H4L.Blocks.start (fun k => 2 ^ k) n + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp [R4.H4L.Blocks.start]
    | succ n ih =>
      rw [R4.H4L.Blocks.start_succ, pow_succ]
      omega
  have h : R4.H4L.Blocks.start (fun k => 2 ^ k) (k + 1) ≤ 4 * 2 ^ k := by
    have := s (k + 1)
    rw [pow_succ] at this
    omega
  have h' : (R4.H4L.Blocks.start (fun k => 2 ^ k) (k + 1) : ℝ) ≤ 4 * 2 ^ k := by
    exact_mod_cast h
  push_cast
  linarith

/-! ### The two-player ladder -/

theorem pairNS_nonvacuous :
    ∃ κ : Kernel HatPair.JointInput HatPair.Output, HatPair.PairNS κ :=
  let ⟨κ, _, h⟩ := HatPair.exists_pairNS
  ⟨κ, h⟩

theorem multiPartyNS_nonvacuous :
    ∃ κ : Kernel HatPair.JointInput HatPair.Output, HatClaimB.MultiPartyNS κ :=
  let ⟨κ, _, h⟩ := HatLadder.multiParty_satisfiable
  ⟨κ, h⟩

/-- Every player guesses with its own fair coin: pair and one-party no-signalling. -/
theorem ladder_instance :
    HatPair.PairNS (Kernel.const HatPair.JointInput
        (Measure.infinitePi fun _ : ℕ => HatClaimB.coin)) ∧
      HatClaimB.OnePartyNS (Kernel.const HatPair.JointInput
        (Measure.infinitePi fun _ : ℕ => HatClaimB.coin)) :=
  have h := HatLadder.multi_pair HatClaimB.multiPartyNS_fairGuesses
  ⟨h, HatLadder.pair_one h⟩

theorem share_pairNS_instance :
    ∃ κ : Kernel HatPair.JointInput HatPair.Output, ∃ _ : IsMarkovKernel κ, HatPair.PairNS κ ∧
      ∀ᵐ p ∂HatPair.law (κ.comap HatPair.gameInput HatPair.measurable_gameInput),
        Tendsto (fun n => HatPair.share n p) atTop (𝓝 (1 / 2)) := by
  obtain ⟨κ, hκ, h⟩ := HatPair.exists_pairNS
  exact ⟨κ, hκ, h, HatPair.share_tendsto_half_of_pairNS κ h⟩

/-! ### The infinite game of the two papers -/

theorem comment_conjecture_instance :
    ∃ (e : HatGame.Model) (_ : HatGame.Model.NoSignalling e)
      (hm : Measurable (HatGame.Model.law e)),
      ∀ᵐ p ∂HatGame.Model.game e (HatGame.Model.measurableAlong_of_measurable hm),
        Tendsto (fun n => (HatGame.numWinners n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  obtain ⟨e, h, hm⟩ := HatGame.hypotheses_satisfiable
  exact ⟨e, h, hm, (HatGame.comment_conjecture e h hm).2.2⟩

theorem share_aemeasurable_instance :
    ∃ (e : HatGame.Model), HatGame.Model.TailNoSignalling e ∧
      ∃ κ : Kernel HatGame.Seq HatGame.Seq, IsMarkovKernel κ ∧
        (HatGame.coin ⊗ₘ κ).map HatGame.winners = HatGame.coin := by
  obtain ⟨e, hT, hm⟩ := HatGame.aemeasurable_hypotheses_satisfiable
  obtain ⟨κ, hκ, _, h, _⟩ := HatGame.share_tendsto_half_of_aemeasurable e hT hm
  exact ⟨e, hT, κ, hκ, h⟩

/-! ### Representatives of tail classes -/

theorem representatives_nonvacuous :
    ∃ G : Set HatChoice.Hats, ∀ x, ∃! y, y ∈ G ∧ HatChoice.Tail y x := by
  obtain ⟨g, hg, -⟩ := HatChoice.exists_isChoice fun _ => false
  refine ⟨{y | g y = y}, fun x => ⟨g x, ⟨hg.const _ _ (hg.mem x), hg.mem x⟩, ?_⟩⟩
  rintro y ⟨hy, hyx⟩
  exact (show g y = y from hy).symm.trans (hg.const _ _ hyx)

theorem choice_nonvacuous : ∃ g : HatChoice.Hats → HatChoice.Hats, HatChoice.IsChoice g :=
  let ⟨g, hg, _⟩ := HatChoice.exists_isChoice fun _ => false
  ⟨g, hg⟩

theorem representatives_instance :
    ∃ G : Set HatChoice.Hats, (∀ x, ∃! y, y ∈ G ∧ HatChoice.Tail y x) ∧
      ¬ NullMeasurableSet G HatChoice.fair :=
  let ⟨G, h⟩ := representatives_nonvacuous
  ⟨G, h, HatChoice.representatives_not_nullMeasurable h⟩

/-! ### Laws with and without measurability; finite examples -/

theorem pairMeas_not_aemeasurable_instance :
    ∃ law : (ℕ → Bool) → Measure (ℕ → Bool),
      (∀ x, IsProbabilityMeasure (law x)) ∧ R4.H4L.PairWeak.PairMeas law ∧
        R4.H4L.PairWeak.PairNoSig (fun _ _ => False) law ∧ ¬ AEMeasurable law (R3.H3.hats ℕ) :=
  R4.H4L.PairWeak.exists_pairMeas_not_aemeasurable fun _ _ => False

theorem equalHats_marginal_instance :
    R4.H4.Law.equalHats.map (fun x => x true) = HatGame.fair :=
  R4.H4.Law.equalHats_marginal true

end R8.H8B.OpenB

#print axioms R8.H8B.OpenB.gauss_sq_nonvacuous
#print axioms R8.H8B.OpenB.gauss_hyperplane_nonvacuous
#print axioms R8.H8B.OpenB.gauss_sign_mul_nonvacuous
#print axioms R8.H8B.OpenB.gauss_sq_instance
#print axioms R8.H8B.OpenB.gauss_hyperplane_instance
#print axioms R8.H8B.OpenB.gauss_sign_mul_instance
#print axioms R8.H8B.OpenB.blocks_bounded_nonvacuous
#print axioms R8.H8B.OpenB.blocks_polynomial_nonvacuous
#print axioms R8.H8B.OpenB.blocks_summable_nonvacuous
#print axioms R8.H8B.OpenB.blocks_summable_instance
#print axioms R8.H8B.OpenB.blocks_polynomial_instance
#print axioms R8.H8B.OpenB.guess_nonvacuous
#print axioms R8.H8B.OpenB.wins_guess_nonvacuous
#print axioms R8.H8B.OpenB.guess_instance
#print axioms R8.H8B.OpenB.no_limit_of_fraction_nonvacuous
#print axioms R8.H8B.OpenB.pairNS_nonvacuous
#print axioms R8.H8B.OpenB.multiPartyNS_nonvacuous
#print axioms R8.H8B.OpenB.ladder_instance
#print axioms R8.H8B.OpenB.share_pairNS_instance
#print axioms R8.H8B.OpenB.comment_conjecture_instance
#print axioms R8.H8B.OpenB.share_aemeasurable_instance
#print axioms R8.H8B.OpenB.representatives_nonvacuous
#print axioms R8.H8B.OpenB.choice_nonvacuous
#print axioms R8.H8B.OpenB.representatives_instance
#print axioms R8.H8B.OpenB.pairMeas_not_aemeasurable_instance
#print axioms R8.H8B.OpenB.equalHats_marginal_instance
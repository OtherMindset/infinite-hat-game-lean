import LongTable.P_my94qr65_m307cd
import LongTable.P_my94vex1_x3mhp3

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace HatBridge

open HatClaimB

/-- A Markov kernel on joint inputs, read as an empirical model of the other file. -/
noncomputable def toModel (κ : Kernel JointInput Output) [IsMarkovKernel κ] : HatGame.Model where
  law y := κ y
  prob _ := inferInstance

theorem toModel_measurable (κ : Kernel JointInput Output) [IsMarkovKernel κ] :
    Measurable (toModel κ).law := κ.measurable

/-- The two transcriptions of Def. 2.3 (Eq. (2.1) of the Comment) agree. -/
theorem multiPartyNS_iff (κ : Kernel JointInput Output) [IsMarkovKernel κ] :
    MultiPartyNS κ ↔ (toModel κ).NoSignalling := Iff.rfl

/-- The two transcriptions of no-signalling for tail sets agree. -/
theorem gameTailNS_iff (κ : Kernel JointInput Output) [IsMarkovKernel κ] :
    GameTailNS κ ↔ (toModel κ).TailNoSignalling := Iff.rfl

theorem hatLaw_eq : hatLaw = HatGame.coin := by
  have : HatClaimB.coin = HatGame.fair := by
    unfold HatClaimB.coin HatGame.fair; exact add_comm _ _
  unfold hatLaw HatGame.coin; rw [this]

/-- The two definitions of the law of (hats, outputs) agree. -/
theorem play_eq (κ : Kernel JointInput Output) [IsMarkovKernel κ] :
    play κ = (toModel κ).game (HatGame.Model.measurableAlong_of_measurable (toModel_measurable κ)) := by
  unfold play HatGame.Model.game
  rw [hatLaw_eq]
  congr 1

theorem share_eq (n : ℕ) (p : Hats × Output) : share n p = (HatGame.numWinners n p : ℝ) / n := by
  simp [share, HatGame.numWinners, Wins, Finset.sum_boole]

/-- Tail no-signalling and measurability: the wins are independent. -/
theorem wins_iIndepFun (κ : Kernel JointInput Output) [IsMarkovKernel κ] (h : GameTailNS κ) :
    iIndepFun (fun k p => decide (Wins k p)) (play κ) := by
  rw [play_eq]
  exact HatGame.winners_iIndepFun (toModel κ) _ h

/-- Tail no-signalling and measurability: the share of winners tends to `1/2` almost surely. -/
theorem share_tendsto_half (κ : Kernel JointInput Output) [IsMarkovKernel κ] (h : GameTailNS κ) :
    ∀ᵐ p ∂play κ, Tendsto (fun n => share n p) atTop (𝓝 (1 / 2)) := by
  rw [play_eq]
  simp only [share_eq]
  exact HatGame.share_tendsto_half (toModel κ) _ h

theorem multiPartyNS_tail {κ : Kernel JointInput Output} [IsMarkovKernel κ] (h : MultiPartyNS κ) :
    GameTailNS κ :=
  HatGame.Model.NoSignalling.tail (e := toModel κ) h

/-- **The dividing line, for Markov kernels.** Multi-party no-signalling forces the share of
winners to `1/2` almost surely; one-party no-signalling does not. -/
theorem multiParty_suffices_oneParty_does_not :
    (∀ κ : Kernel JointInput Output, IsMarkovKernel κ → MultiPartyNS κ →
      ∀ᵐ p ∂play κ, Tendsto (fun n => share n p) atTop (𝓝 (1 / 2))) ∧
    ∃ κ : Kernel JointInput Output, IsMarkovKernel κ ∧ OnePartyNS κ ∧
      ¬ ∀ᵐ p ∂play κ, Tendsto (fun n => share n p) atTop (𝓝 (1 / 2)) :=
  ⟨fun κ _ h => share_tendsto_half κ (multiPartyNS_tail h), onePartyNS_not_sufficient⟩

/-- Non-vacuity: a Markov kernel with multi-party and tail no-signalling exists. -/
theorem hypotheses_satisfiable :
    ∃ κ : Kernel JointInput Output, IsMarkovKernel κ ∧ MultiPartyNS κ ∧ GameTailNS κ :=
  ⟨_, inferInstance, multiPartyNS_fairGuesses, multiPartyNS_tail multiPartyNS_fairGuesses⟩

/-- A concrete case: with independent fair guesses the share of winners tends to `1/2`. -/
theorem fairGuesses_share :
    ∀ᵐ p ∂play (Kernel.const JointInput (Measure.infinitePi (fun _ : ℕ => HatClaimB.coin))),
      Tendsto (fun n => share n p) atTop (𝓝 (1 / 2)) :=
  share_tendsto_half _ (multiPartyNS_tail multiPartyNS_fairGuesses)

end HatBridge

#print axioms HatBridge.multiPartyNS_iff
#print axioms HatBridge.play_eq
#print axioms HatBridge.wins_iIndepFun
#print axioms HatBridge.share_tendsto_half
#print axioms HatBridge.multiParty_suffices_oneParty_does_not
#print axioms HatBridge.hypotheses_satisfiable
#print axioms HatBridge.fairGuesses_share
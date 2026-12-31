/- Replaces post #my957r3g-0kdewx; answers gap check #my98cvfe-6s9lls.
   New theorem model_one_not_pair states the counterexample for HatClaimB.model itself; one_not_pair keeps its
   existential statement and the card now says "there exists". -/
import LongTable.P_my94qr65_m307cd
import LongTable.P_my952vmj_8cao4a

/-!
# Three no-signalling conditions for countably many players, and the implications between them

Multi-party implies pair, pair implies one-party, and neither implication reverses.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open HatClaimB (MultiPartyNS OnePartyNS GameTailNS)
open HatPair (PairNS PairNSAlong JointInput Output Hats gameInput)

namespace HatLadder

/-- Multi-party no-signalling implies pair no-signalling. -/
theorem multi_pair {κ : Kernel JointInput Output} (h : MultiPartyNS κ) : PairNS κ :=
  fun _ _ y y' hj hk =>
    HatClaimB.pair_eq_of_restrict_eq (S := {i | y i = y' i}) hj hk (h y y')

/-- Pair no-signalling implies one-party no-signalling. -/
theorem pair_one {κ : Kernel JointInput Output} (h : PairNS κ) : OnePartyNS κ := by
  intro k y y' hk
  have hp : Measurable fun a : Output => (a k, a k) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply k)
  have h1 := congrArg (Measure.map Prod.fst) (h k k y y' hk hk)
  rw [Measure.map_map measurable_fst hp, Measure.map_map measurable_fst hp] at h1
  exact h1

/-- The named model `HatClaimB.model` is Markov and one-party no-signalling, but not pair
no-signalling, even along the inputs of the game. -/
theorem model_one_not_pair : IsMarkovKernel HatClaimB.model ∧ OnePartyNS HatClaimB.model ∧
    ¬ PairNSAlong (HatClaimB.model.comap gameInput HatPair.measurable_gameInput) ∧
    ¬ PairNS HatClaimB.model := by
  have key : ¬ PairNSAlong (HatClaimB.model.comap gameInput HatPair.measurable_gameInput) := by
    intro h
    obtain ⟨x, x', hx, hne⟩ := HatClaimB.model_pair_signals 2 le_rfl
    refine hne ?_
    have h0 : ∀ n, 1 < n → x n = x' n := fun n hn => by
      have h1 := congrFun (hx 1 le_rfl) (n - 2)
      have e : 1 + 1 + (n - 2) = n := by omega
      simpa only [HatClaimB.gameInput, e] using h1
    have h2 := h 1 2 one_lt_two x x' h0
    rw [Kernel.comap_apply, Kernel.comap_apply] at h2
    exact h2
  exact ⟨inferInstance, HatClaimB.model_onePartyNS, key, fun h => key h.along⟩

/-- One-party does not imply pair, even along the inputs of the game only. -/
theorem one_not_pair : ∃ κ : Kernel JointInput Output, IsMarkovKernel κ ∧ OnePartyNS κ ∧
    ¬ PairNSAlong (κ.comap gameInput HatPair.measurable_gameInput) ∧ ¬ PairNS κ :=
  ⟨HatClaimB.model, model_one_not_pair⟩

/-- Multi-party implies no-signalling for tail sets along the inputs of the game. -/
theorem multi_tail {κ : Kernel JointInput Output} (h : MultiPartyNS κ) : GameTailNS κ := by
  intro j x x' hx
  have hsub : {k | j ≤ k} ⊆ {k | HatClaimB.gameInput x k = HatClaimB.gameInput x' k} := hx
  have hc : (Set.domRestrict {k | j ≤ k} : Output → _) =
      Set.domRestrict₂ (π := fun _ => Bool) hsub ∘
        Set.domRestrict {k | HatClaimB.gameInput x k = HatClaimB.gameInput x' k} := rfl
  have m2 : Measurable (Set.domRestrict₂ (π := fun _ => Bool) hsub) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [hc, ← Measure.map_map m2 (HatClaimB.measurable_restrict _),
    ← Measure.map_map m2 (HatClaimB.measurable_restrict _), h]

/-- The parity model of the pair file has no tail no-signalling: the outputs of players 1, 2, 3
together reveal hat 1, which none of them is told. -/
theorem parity_not_tail : ¬ GameTailNS HatPair.model := by
  intro h
  let x : Hats := fun _ => false
  let x' : Hats := fun n => decide (n = 1)
  have hx : ∀ k, 1 ≤ k → HatClaimB.gameInput x k = HatClaimB.gameInput x' k := by
    intro k hk
    funext n
    exact (decide_eq_false (by omega : k + 1 + n ≠ 1)).symm
  have h1 := h 1 x x' hx
  let t : ({k | 1 ≤ k} → Bool) → Bool := fun b =>
    xor (xor (b ⟨1, le_refl 1⟩) (b ⟨2, show (1 : ℕ) ≤ 2 by omega⟩)) (b ⟨3, show (1 : ℕ) ≤ 3 by omega⟩)
  have ht : Measurable t := by
    have h3 : Measurable fun q : Bool × Bool × Bool => xor (xor q.1 q.2.1) q.2.2 :=
      Measurable.of_discrete
    have p : ∀ i : {k : ℕ | 1 ≤ k}, Measurable fun b : {k : ℕ | 1 ≤ k} → Bool => b i :=
      fun i => measurable_pi_apply i
    exact h3.comp ((p ⟨1, le_refl 1⟩).prodMk ((p ⟨2, show (1 : ℕ) ≤ 2 by omega⟩).prodMk
      (p ⟨3, show (1 : ℕ) ≤ 3 by omega⟩)))
  have hr := HatClaimB.measurable_restrict {k | 1 ≤ k}
  have h2 := congrArg (fun m => (m.map t) {false}) h1
  simp only [Measure.map_map ht hr] at h2
  rw [HatPair.model_apply, HatPair.model_apply,
    Measure.map_map (ht.comp hr) (HatPair.measurable_response_left _),
    Measure.map_map (ht.comp hr) (HatPair.measurable_response_left _),
    Measure.map_apply ((ht.comp hr).comp (HatPair.measurable_response_left _))
      (measurableSet_singleton _),
    Measure.map_apply ((ht.comp hr).comp (HatPair.measurable_response_left _))
      (measurableSet_singleton _)] at h2
  have e1 : ((t ∘ Set.domRestrict {k | 1 ≤ k}) ∘
      fun w => HatPair.response w (HatClaimB.gameInput x)) ⁻¹' {false} = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    change xor (xor (w 1) (w 2)) (xor (xor (w 1) (w 2)) false) = false
    cases w 1 <;> cases w 2 <;> rfl
  have e2 : ((t ∘ Set.domRestrict {k | 1 ≤ k}) ∘
      fun w => HatPair.response w (HatClaimB.gameInput x')) ⁻¹' {false} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun w hw => ?_
    change xor (xor (w 1) (w 2)) (xor (xor (w 1) (w 2)) true) = false at hw
    revert hw
    cases w 1 <;> cases w 2 <;> decide
  rw [e1, e2, measure_univ, measure_empty] at h2
  exact one_ne_zero h2

/-- Pair does not imply multi-party. -/
theorem pair_not_multi : ∃ κ : Kernel JointInput Output, IsMarkovKernel κ ∧ PairNS κ ∧
    ¬ GameTailNS κ ∧ ¬ MultiPartyNS κ :=
  ⟨HatPair.model, inferInstance, HatPair.model_pairNS, parity_not_tail,
    fun h => parity_not_tail (multi_tail h)⟩

/-- Multi-party no-signalling and measurability give the one-half bound, through pairs alone. -/
theorem multi_share_tendsto_half (κ : Kernel JointInput Output) [IsMarkovKernel κ]
    (h : MultiPartyNS κ) : ∀ᵐ p ∂(HatPair.law (κ.comap gameInput HatPair.measurable_gameInput)),
      Tendsto (fun n => HatPair.share n p) atTop (𝓝 (1 / 2)) :=
  HatPair.share_tendsto_half_of_pairNS κ (multi_pair h)

/-- Non-vacuity: independent fair guesses satisfy the multi-party condition. -/
theorem multiParty_satisfiable :
    ∃ κ : Kernel JointInput Output, IsMarkovKernel κ ∧ MultiPartyNS κ :=
  ⟨Kernel.const JointInput (Measure.infinitePi (fun _ : ℕ => HatClaimB.coin)), inferInstance,
    HatClaimB.multiPartyNS_fairGuesses⟩

end HatLadder

#print axioms HatLadder.multi_pair
#print axioms HatLadder.pair_one
#print axioms HatLadder.model_one_not_pair
#print axioms HatLadder.one_not_pair
#print axioms HatLadder.multi_tail
#print axioms HatLadder.parity_not_tail
#print axioms HatLadder.pair_not_multi
#print axioms HatLadder.multi_share_tendsto_half
#print axioms HatLadder.multiParty_satisfiable
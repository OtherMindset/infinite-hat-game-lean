import LongTable.P_my94qr65_m307cd

/-! Explicit inputs at which the one-party model `HatClaimB.model` of post my94qr65-m307cd signals to
a pair of players. That it is not pair-no-signalling is `HatLadder.model_one_not_pair` (post
my98s0ws-a7ofvi); here the inputs and the two probabilities are named.

`model_pair_inputs` is a closed statement. Its first clause writes the model out. In the second and
third, players 1 and 2 have the same input at `y = 0` and at `y' j n = (j = 0)`, and the probability
that their two outputs are equal is 1 at `y` and 0 at `y'`. In the last, the two inputs come from
two colourings of the hats that differ only in hat 1. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace R11.H11B.Inputs

open HatClaimB

lemma eq_prob (y : JointInput) (c : Bool) (h : ∀ r, response r y 2 = xor c (response r y 1)) :
    (model y).map (fun a => (a 1, a 2)) {q | q.1 = q.2} = if c then 0 else 1 := by
  have hm : Measurable fun a : Output => (a 1, a 2) :=
    (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
  rw [model_apply, Measure.map_map hm measurable_from_top,
    coin_map_apply _ (Set.toFinite _).measurableSet]
  cases c <;> simp [Set.indicator, h, ENNReal.inv_two_add_inv_two]

theorem model_pair_inputs :
    (∀ y : ℕ → ℕ → Bool, HatClaimB.model y =
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true).map
        (fun (r : Bool) (k : ℕ) => match k with
          | 0 => r
          | m + 1 => xor (xor r (y 0 0)) (y m 0))) ∧
    (let y : ℕ → ℕ → Bool := fun _ _ => false
     let y' : ℕ → ℕ → Bool := fun j _ => decide (j = 0)
     y 1 = y' 1 ∧ y 2 = y' 2 ∧
       (HatClaimB.model y).map (fun a => (a 1, a 2)) {q | q.1 = q.2} = 1 ∧
       (HatClaimB.model y').map (fun a => (a 1, a 2)) {q | q.1 = q.2} = 0) ∧
    (let x : ℕ → Bool := fun _ => false
     let x' : ℕ → Bool := fun i => decide (i = 1)
     let g : (ℕ → Bool) → ℕ → ℕ → Bool := fun x j n => x (j + 1 + n)
     (∀ i, i ≠ 1 → x i = x' i) ∧ g x 1 = g x' 1 ∧ g x 2 = g x' 2 ∧
       (HatClaimB.model (g x)).map (fun a => (a 1, a 2)) {q | q.1 = q.2} = 1 ∧
       (HatClaimB.model (g x')).map (fun a => (a 1, a 2)) {q | q.1 = q.2} = 0) := by
  refine ⟨fun y => ?_, ?_, ?_⟩
  · show coin.map (fun r => response r y) = coin.map _
    congr 1
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · exact eq_prob _ false fun r => by cases r <;> rfl
    · exact eq_prob _ true fun r => by cases r <;> rfl
  · refine ⟨fun i hi => (decide_eq_false hi).symm, ?_, ?_, ?_, ?_⟩
    · funext n; exact (decide_eq_false (by omega : 1 + 1 + n ≠ 1)).symm
    · funext n; exact (decide_eq_false (by omega : 2 + 1 + n ≠ 1)).symm
    · exact eq_prob _ false fun r => by cases r <;> rfl
    · exact eq_prob _ true fun r => by cases r <;> rfl

/-- With all reports `false`, players 1 and 2 guess alike with probability 1. -/
theorem model_pair_inputs_instance :
    (HatClaimB.model (fun _ _ => false)).map (fun a => (a 1, a 2)) {q | q.1 = q.2} = 1 :=
  model_pair_inputs.2.1.2.2.1

end R11.H11B.Inputs

#print axioms R11.H11B.Inputs.model_pair_inputs
#print axioms R11.H11B.Inputs.model_pair_inputs_instance
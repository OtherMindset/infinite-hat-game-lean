import LongTable.P_my952vmj_8cao4a
import LongTable.P_myao9b4z_2sa34m

/-!
# The game on [0,1]: no-signalling for pairs does not make the wins independent

The root `t` is uniform on `[0,1]` and `B` is the baker's map. The players of the preprint are
`k = 1, 2, ...`: player `k` receives `B^k t` and wins when the answer is `2 B^(k-1) t - B^k t`. Here player
`j = k - 1` is numbered from `0`: it receives `B^(j+1) t` and wins when the answer is
`2 B^j t - B^(j+1) t`.

`pairs_not_independent`: there is a Markov kernel from joint inputs in `[0,1]` to joint outputs in which the
joint law of any two outputs depends only on the inputs of these two players, every player wins with
probability `1/2`, any two players both win with probability `1/4`, but players `1, 2, 3` all win with
probability `1/4` instead of `1/8`; so the win indicators are not mutually independent. The kernel is
`HatPair.model` (post my952vmj-8cao4a) read through the binary digits of the inputs (post myao9b4z-2sa34m).

Every definition that a statement uses is in this file; the `_match` theorems say that they are
those of post myao9b4z-2sa34m.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal unitInterval

namespace R11.H11D.UnitPairs

/-- The baker's map: `2x` if `x < 1/2`, and `2x - 1` otherwise. -/
noncomputable def baker (x : I) : I :=
  if h : (x : ℝ) < 1 / 2 then ⟨2 * x, by have := x.2.1; constructor <;> linarith⟩
  else ⟨2 * x - 1, by have := x.2.2; rw [not_lt] at h; constructor <;> linarith⟩

/-- The joint input at the root `t`: player `j` receives `B^(j+1) t`. -/
noncomputable def told (t : I) : ℕ → I := fun j => baker^[j + 1] t

/-- Player `j` wins at the root `p.1` and the outputs `p.2`: its answer, read as `0` or `1`, is
`2 B^j t - B^(j+1) t`. -/
def Win (j : ℕ) (p : I × (ℕ → Bool)) : Prop :=
  (if p.2 j = true then (1 : ℝ) else 0) = 2 * (baker^[j] p.1 : ℝ) - (baker^[j + 1] p.1 : ℝ)

/-- The win indicator of player `j`: `1` for a win, `0` otherwise. -/
noncomputable def R (j : ℕ) (p : I × (ℕ → Bool)) : ℝ := open Classical in if Win j p then 1 else 0

/-- No-signalling for pairs: the joint law of two outputs depends only on these two players' inputs. -/
def PairNoSig (κ : Kernel (ℕ → I) (ℕ → Bool)) : Prop :=
  ∀ (j k : ℕ) (y y' : ℕ → I), y j = y' j → y k = y' k →
    (κ y).map (fun a => (a j, a k)) = (κ y').map (fun a => (a j, a k))

lemma told_match (t : I) : told t = R8.H8E.UnitInterval.told t := rfl

lemma measurable_told : Measurable told := R8.H8E.UnitInterval.measurable_told

/-- The law of (root, outputs): `t` uniform on `[0,1]`, then outputs drawn from `κ (told t)`. -/
noncomputable def law (κ : Kernel (ℕ → I) (ℕ → Bool)) : Measure (I × (ℕ → Bool)) :=
  (volume : Measure I) ⊗ₘ κ.comap told measurable_told

theorem win_match (j : ℕ) (t : I) (a : ℕ → Bool) :
    Win j (t, a) ↔ R8.H8E.UnitInterval.Correct t a j := Iff.rfl

theorem pairNoSig_match (κ : Kernel (ℕ → I) (ℕ → Bool)) :
    PairNoSig κ ↔ R8.H8E.UnitInterval.PairNS κ := Iff.rfl

theorem law_match (κ : Kernel (ℕ → I) (ℕ → Bool)) :
    law κ = (volume : Measure I) ⊗ₘ
      κ.comap R8.H8E.UnitInterval.told R8.H8E.UnitInterval.measurable_told := rfl

/-! ## The kernel -/

/-- `HatPair.model` read through the binary digits of the inputs: `w` is a sequence of fair bits; player
`j ≠ 3` answers `w j`, and player `3` answers `w 1 + w 2 +` the first three digits of the input of
player `0`, mod 2. -/
noncomputable def model : Kernel (ℕ → I) (ℕ → Bool) :=
  HatPair.model.comap _ R8.H8E.UnitInterval.measurable_allBits

instance : IsMarkovKernel model := by unfold model; infer_instance

lemma model_pairNoSig : PairNoSig model := fun j k _ _ hj hk =>
  HatPair.model_pairNS j k _ _ (congrArg R8.H8E.UnitInterval.bits hj)
    (congrArg R8.H8E.UnitInterval.bits hk)

/-- Replace the root by its digits. -/
noncomputable def digits (p : I × (ℕ → Bool)) : (ℕ → Bool) × (ℕ → Bool) :=
  (R8.H8E.UnitInterval.bits p.1, p.2)

lemma measurable_digits : Measurable digits :=
  (R8.H8E.UnitInterval.measurable_bits.comp measurable_fst).prodMk measurable_snd

lemma win_iff (j : ℕ) (p : I × (ℕ → Bool)) : Win j p ↔ HatPair.win j (digits p) = true := by
  rw [show Win j p ↔ R8.H8E.UnitInterval.Correct p.1 p.2 j from Iff.rfl,
    R8.H8E.UnitInterval.correct_iff]
  exact decide_eq_true_iff.symm

/-- The law of (digits of the root, outputs) is the law of the game on bits for `HatPair.model`. -/
lemma law_digits {S : Set ((ℕ → Bool) × (ℕ → Bool))} (hS : MeasurableSet S) :
    law model (digits ⁻¹' S) = HatPair.law HatPair.along S := by
  have h2 : HatPair.hatLaw = (volume : Measure I).map R8.H8E.UnitInterval.bits :=
    R8.H8E.UnitInterval.map_bits.symm
  rw [law, HatPair.law, Measure.compProd_apply (measurable_digits hS), Measure.compProd_apply hS, h2,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) R8.H8E.UnitInterval.measurable_bits]
  refine lintegral_congr fun t => ?_
  have e : (model.comap told measurable_told) t = HatPair.along (R8.H8E.UnitInterval.bits t) := by
    change HatPair.model (fun j => R8.H8E.UnitInterval.bits (R8.H8E.UnitInterval.told t j)) = _
    rw [R8.H8E.UnitInterval.bits_told]
    rfl
  rw [e]
  rfl

lemma measurableSet_win' (j : ℕ) : MeasurableSet (HatPair.win j ⁻¹' {true}) :=
  HatPair.measurable_win j (measurableSet_singleton true)

lemma prob_one (j : ℕ) : law model {p | Win j p} = 1 / 2 := by
  have : {p | Win j p} = digits ⁻¹' (HatPair.win j ⁻¹' {true}) := by ext p; exact win_iff j p
  rw [this, law_digits (measurableSet_win' j), HatPair.prob_win HatPair.along HatPair.model_pairNS.along]
  simp

lemma prob_two {j k : ℕ} (h : j < k) : law model {p | Win j p ∧ Win k p} = 1 / 4 := by
  have : {p | Win j p ∧ Win k p} =
      digits ⁻¹' (HatPair.win j ⁻¹' {true} ∩ HatPair.win k ⁻¹' {true}) := by
    ext p; exact and_congr (win_iff j p) (win_iff k p)
  rw [this, law_digits ((measurableSet_win' j).inter (measurableSet_win' k)),
    HatPair.prob_pair HatPair.along HatPair.model_pairNS.along h, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

lemma prob_three : law model {p | Win 1 p ∧ Win 2 p ∧ Win 3 p} = 1 / 4 := by
  have : {p | Win 1 p ∧ Win 2 p ∧ Win 3 p} = digits ⁻¹' (HatPair.win 1 ⁻¹' {true} ∩
      HatPair.win 2 ⁻¹' {true} ∩ HatPair.win 3 ⁻¹' {true}) := by
    ext p
    exact (and_congr (win_iff 1 p) (and_congr (win_iff 2 p) (win_iff 3 p))).trans and_assoc.symm
  rw [this, law_digits (((measurableSet_win' 1).inter (measurableSet_win' 2)).inter
    (measurableSet_win' 3)), HatPair.prob_one_two_three, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

lemma R_preimage (j : ℕ) : R j ⁻¹' {1} = {p | Win j p} := by
  ext p
  by_cases h : Win j p <;> simp [R, h]

/-- Under mutual independence of the win indicators, three players who each win with probability `1/2`
would all win with probability `1/8`. -/
lemma not_indep : ¬ iIndepFun R (law model) := by
  intro h
  have h1 := h.measure_inter_preimage_eq_mul {1, 2, 3} (sets := fun _ => {1})
    fun _ _ => measurableSet_singleton 1
  have h3 : (⋂ i ∈ ({1, 2, 3} : Finset ℕ), R i ⁻¹' {1}) = {p | Win 1 p ∧ Win 2 p ∧ Win 3 p} := by
    ext p; simp [R_preimage]
  rw [h3, prob_three] at h1
  simp only [R_preimage, prob_one, Finset.prod_const] at h1
  rw [show ({1, 2, 3} : Finset ℕ).card = 3 from rfl] at h1
  have := congrArg ENNReal.toReal h1
  norm_num at this

/-- **Pairs are not enough for independence, for the game on `[0,1]`.** -/
theorem pairs_not_independent : ∃ κ : Kernel (ℕ → I) (ℕ → Bool), IsMarkovKernel κ ∧ PairNoSig κ ∧
    (∀ j, law κ {p | Win j p} = 1 / 2) ∧
    (∀ j k, j ≠ k → law κ {p | Win j p ∧ Win k p} = 1 / 4) ∧
    law κ {p | Win 1 p ∧ Win 2 p ∧ Win 3 p} = 1 / 4 ∧
    ¬ iIndepFun R (law κ) := by
  refine ⟨model, inferInstance, model_pairNoSig, prob_one, fun j k h => ?_, prob_three, not_indep⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact prob_two h
  · rw [← prob_two h]
    congr 1
    ext p
    exact and_comm

/-- The two printed players `k = 1, 2` are players `0, 1` here: for some Markov kernel with no-signalling
for pairs they both win with probability `1/4`, while the win indicators are not independent. -/
theorem pairs_not_independent_instance : ∃ κ : Kernel (ℕ → I) (ℕ → Bool), IsMarkovKernel κ ∧
    law κ {p | Win 0 p ∧ Win 1 p} = 1 / 4 ∧ ¬ iIndepFun R (law κ) := by
  obtain ⟨κ, h1, -, -, h2, -, h3⟩ := pairs_not_independent
  exact ⟨κ, h1, h2 0 1 (by decide), h3⟩

end R11.H11D.UnitPairs

#print axioms R11.H11D.UnitPairs.pairs_not_independent
#print axioms R11.H11D.UnitPairs.pairs_not_independent_instance
#print axioms R11.H11D.UnitPairs.win_match
#print axioms R11.H11D.UnitPairs.pairNoSig_match
#print axioms R11.H11D.UnitPairs.law_match
import LongTable.P_my96g2tc_zmnts3

/-!
# The Comment's mixed models d and e

arXiv:2604.20756v2, line 123: `g_j` is the axiom-of-choice strategy `g` with the outputs of the
first `j` players flipped, `e_j` the model of `g_j`, `d = (e_0 + e_1)/2` and
`e = Σ_j 2^{-(j+1)} e_j`. Line 148 says, without a proof for `e`, that measurability fails.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace HatMixed

open HatGame HatInclusion

/-- The input-output map of `g_j`: the strategy of `g` with the outputs of players `k < j`
flipped. -/
def flipMap (g : Seq → Seq) (j : ℕ) (u : ℕ → Seq) : Seq :=
  fun k => xor (HatChoice.ioMap g u k) (decide (k < j))

/-- `e_j`, for every joint input. -/
noncomputable def eJ (g : Seq → Seq) (j : ℕ) : Model := detModel (flipMap g j)

/-- `d = (e_0 + e_1)/2`. -/
noncomputable def dModel (g : Seq → Seq) : Model where
  law u := (2⁻¹ : ℝ≥0∞) • (eJ g 0).law u + (2⁻¹ : ℝ≥0∞) • (eJ g 1).law u
  prob u := ⟨by
    have := (eJ g 0).prob u
    have := (eJ g 1).prob u
    simp [ENNReal.inv_two_add_inv_two]⟩

lemma tsum_half : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 1 := by
  simp_rw [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- `e = Σ_j 2^{-(j+1)} e_j`. -/
noncomputable def eModel (g : Seq → Seq) : Model where
  law u := Measure.sum fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ (j + 1) • (eJ g j).law u
  prob u := ⟨by
    have (j : ℕ) : (eJ g j).law u Set.univ = 1 := ((eJ g j).prob u).measure_univ
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul, this, mul_one]
    exact tsum_half⟩

theorem eJ_law (g : Seq → Seq) (j : ℕ) (u : ℕ → Seq) :
    (eJ g j).law u = Measure.dirac (flipMap g j u) := rfl

/-- `e_0` is the choice strategy itself. -/
theorem eJ_zero (g : Seq → Seq) : eJ g 0 = choiceModel g := by
  unfold eJ choiceModel
  congr 1
  funext u k
  simp [flipMap]

theorem eJ_noSignalling (g : Seq → Seq) (j : ℕ) : (eJ g j).NoSignalling :=
  (detModel_noSignalling_iff _).2 fun k u v h => by simp only [flipMap, HatChoice.ioMap, h]

/-- `d` satisfies Eq. (2.1) of the Comment on all joint inputs. -/
theorem dModel_noSignalling (g : Seq → Seq) : (dModel g).NoSignalling := by
  intro u v
  have hr := Bell.measurable_domRestrict (O := Bool) {j | u j = v j}
  simp only [dModel, Measure.map_add _ _ hr, Measure.map_smul _ hr.aemeasurable,
    eJ_noSignalling g _ u v]

/-- `e` satisfies Eq. (2.1) of the Comment on all joint inputs. -/
theorem eModel_noSignalling (g : Seq → Seq) : (eModel g).NoSignalling := by
  intro u v
  have hr := Bell.measurable_domRestrict (O := Bool) {j | u j = v j}
  simp only [eModel, Measure.map_sum hr.aemeasurable, Measure.map_smul _ hr.aemeasurable,
    eJ_noSignalling g _ u v]

/-- Under each `e_j`, all but finitely many players win. -/
theorem flip_finite_losers {g : Seq → Seq} (hg : HatChoice.IsChoice g) (j : ℕ) (x : Seq) :
    {k | flipMap g j (tails x) k ≠ x k}.Finite := by
  refine ((HatChoice.finite_losers hg x).union (Set.finite_lt_nat j)).subset fun k hk => ?_
  by_cases h : k < j
  · exact Or.inr h
  · refine Or.inl ?_
    have h2 : flipMap g j (tails x) k = HatChoice.guess g k (HatChoice.seen x k) := by
      simp only [flipMap, h, decide_false, Bool.xor_false]; rfl
    exact fun h3 => hk (h2.trans h3)

/-- Under `d`, on every hat assignment, all but finitely many players win. -/
theorem dModel_cofinitelyWinning {g : Seq → Seq} (hg : HatChoice.IsChoice g) :
    CofinitelyWinning (dModel g) := by
  intro x
  change ∀ᵐ a ∂((2⁻¹ : ℝ≥0∞) • (eJ g 0).law (tails x) + (2⁻¹ : ℝ≥0∞) • (eJ g 1).law (tails x)), _
  rw [ae_add_measure_iff]
  constructor <;>
  · refine Measure.ae_smul_measure ?_ _
    rw [eJ_law, ae_dirac_eq]
    exact flip_finite_losers hg _ x

/-- Under `e`, on every hat assignment, almost surely all but finitely many players win. -/
theorem eModel_cofinitelyWinning {g : Seq → Seq} (hg : HatChoice.IsChoice g) :
    CofinitelyWinning (eModel g) := by
  intro x
  change ∀ᵐ a ∂(Measure.sum fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ (j + 1) • (eJ g j).law (tails x)), _
  rw [Measure.ae_sum_iff]
  intro j
  refine Measure.ae_smul_measure ?_ _
  rw [eJ_law, ae_dirac_eq]
  exact flip_finite_losers hg _ x

lemma flipMap_eq_iff (g : Seq → Seq) (j k : ℕ) (u : ℕ → Seq) (b : Bool) :
    flipMap g j u k = b ↔ (k < j ↔ HatChoice.guess g k (u k) ≠ b) := by
  change xor (HatChoice.guess g k (u k)) (decide (k < j)) = b ↔ _
  by_cases h : k < j <;> cases HatChoice.guess g k (u k) <;> cases b <;> simp [h]

lemma measurableSet_out (k : ℕ) (b : Bool) : MeasurableSet {a : Seq | a k = b} :=
  measurableSet_eq_fun (measurable_pi_apply k) measurable_const

lemma eJ_out (g : Seq → Seq) (j k : ℕ) (u : ℕ → Seq) (b : Bool) :
    (eJ g j).law u {a | a k = b} = if flipMap g j u k = b then 1 else 0 := by
  rw [eJ_law, Measure.dirac_apply' _ (measurableSet_out k b)]
  by_cases h : flipMap g j u k = b <;> simp [h]

/-- **Behaviour of `d`, player 0**: a fair coin, for every joint input. -/
theorem dModel_player_zero (g : Seq → Seq) (u : ℕ → Seq) (b : Bool) :
    (dModel g).law u {a | a 0 = b} = 2⁻¹ := by
  simp only [dModel, Measure.add_apply, Measure.smul_apply, smul_eq_mul, eJ_out, flipMap_eq_iff]
  by_cases h : HatChoice.guess g 0 (u 0) = b <;> simp [h]

/-- **Behaviour of `d`, players `k ≥ 1`**: deterministic, the output of `g`. -/
theorem dModel_player_succ (g : Seq → Seq) (u : ℕ → Seq) {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (dModel g).law u {a | a k = b} = if HatChoice.guess g k (u k) = b then 1 else 0 := by
  have h1 : ¬ k < 1 := by omega
  simp only [dModel, Measure.add_apply, Measure.smul_apply, smul_eq_mul, eJ_out, flipMap_eq_iff, h1]
  by_cases h : HatChoice.guess g k (u k) = b <;> simp [h, ENNReal.inv_two_add_inv_two]

lemma tsum_tail (k : ℕ) :
    ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * (if k < j then 1 else 0) = 2⁻¹ ^ (k + 1) := by
  let f : ℕ → ℝ≥0∞ := fun j => 2⁻¹ ^ (j + 1) * (if k < j then 1 else 0)
  have h : ∑ j ∈ Finset.range (k + 1), f j + ∑' j, f (j + (k + 1)) = ∑' j, f j :=
    Summable.sum_add_tsum_nat_add' ENNReal.summable
  have hz : ∑ j ∈ Finset.range (k + 1), f j = 0 := Finset.sum_eq_zero fun j hj => by
    have : ¬ k < j := by have := Finset.mem_range.1 hj; omega
    simp [f, this]
  have h2 (j : ℕ) : f (j + (k + 1)) = 2⁻¹ ^ (k + 1) * 2⁻¹ ^ (j + 1) := by
    have h3 : k < j + (k + 1) := by omega
    have h4 : j + (k + 1) + 1 = (k + 1) + (j + 1) := by omega
    simp only [f, h3, ite_true, mul_one]
    rw [h4, pow_add]
  rw [hz, zero_add] at h
  change ∑' j, f j = _
  rw [← h]
  simp_rw [h2]
  rw [ENNReal.tsum_mul_left, tsum_half, mul_one]

/-- **Behaviour of `e`**: player `k` gives the opposite of `g`'s output with probability
`2^{-(k+1)}`. -/
theorem eModel_opposite (g : Seq → Seq) (u : ℕ → Seq) (k : ℕ) :
    (eModel g).law u {a | a k = !HatChoice.guess g k (u k)} = 2⁻¹ ^ (k + 1) := by
  rw [← tsum_tail k]
  change (Measure.sum fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ (j + 1) • (eJ g j).law u) _ = _
  rw [Measure.sum_apply _ (measurableSet_out k _)]
  refine tsum_congr fun j => ?_
  rw [Measure.smul_apply, smul_eq_mul, eJ_out]
  congr 1
  refine if_congr ?_ rfl rfl
  rw [flipMap_eq_iff]
  have h0 : ∀ b : Bool, b ≠ !b := by decide
  exact iff_true_right (h0 _)

/-- The law of player `k`'s output under `e`, for every joint input. -/
theorem eModel_output (g : Seq → Seq) (u : ℕ → Seq) (k : ℕ) (b : Bool) :
    (eModel g).law u {a | a k = b} =
      if HatChoice.guess g k (u k) = b then 1 - 2⁻¹ ^ (k + 1) else 2⁻¹ ^ (k + 1) := by
  have := (eModel g).prob u
  split_ifs with h
  · have hc : {a : Seq | a k = b} = {a | a k = !HatChoice.guess g k (u k)}ᶜ := by
      ext a
      subst h
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      cases a k <;> cases HatChoice.guess g k (u k) <;> simp
    rw [hc, measure_compl (measurableSet_out k _) (measure_ne_top _ _), eModel_opposite,
      measure_univ]
  · have hb : b = !HatChoice.guess g k (u k) := by
      revert h; cases b <;> cases HatChoice.guess g k (u k) <;> simp
    rw [hb, eModel_opposite]

lemma half_pow_lt {k : ℕ} (hk : 1 ≤ k) : (2⁻¹ : ℝ≥0∞) ^ (k + 1) < 1 - 2⁻¹ ^ (k + 1) := by
  have h1 : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ 2⁻¹ ^ 2 :=
    pow_le_pow_right_of_le_one' (by simp) (by omega)
  have h4 : (2⁻¹ : ℝ≥0∞) ^ 2 = 4⁻¹ := by rw [← ENNReal.inv_pow]; norm_num
  rw [h4] at h1
  refine lt_tsub_iff_right.2 ((add_le_add h1 h1).trans_lt ?_)
  rw [← ENNReal.toReal_lt_toReal (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  norm_num

/-- `e` is genuinely probabilistic for every player: neither output has probability `0` or `1`,
on any joint input. -/
theorem eModel_genuine (g : Seq → Seq) (u : ℕ → Seq) (k : ℕ) (b : Bool) :
    0 < (eModel g).law u {a | a k = b} ∧ (eModel g).law u {a | a k = b} < 1 := by
  have h0 : (0 : ℝ≥0∞) < 2⁻¹ ^ (k + 1) := ENNReal.pow_pos (by simp) _
  have h1 : (2⁻¹ : ℝ≥0∞) ^ (k + 1) < 1 := pow_lt_one₀ (by simp) (by simp) (by omega)
  rw [eModel_output]
  split_ifs
  · exact ⟨tsub_pos_of_lt h1, ENNReal.sub_lt_self (by simp) (by simp) h0.ne'⟩
  · exact ⟨h0, h1⟩

/-- **The Comment's point (ii).** Some choice strategy exists, and for every choice strategy both
mixed models are no-signalling on all joint inputs; on every hat assignment almost surely all but
finitely many players win, so "share → 1/2" has probability `0`; and neither is a Markov kernel,
nor almost everywhere measurable along the game's inputs. -/
theorem mixed_models : (∃ g, HatChoice.IsChoice g) ∧ ∀ g, HatChoice.IsChoice g →
    ∀ m ∈ ({dModel g, eModel g} : Set Model), m.NoSignalling ∧
      (∀ x, ∀ᵐ a ∂m.law (tails x), {k | a k ≠ x k}.Finite) ∧
      (∀ x, m.law (tails x)
        {a | Tendsto (fun n : ℕ => (numWinners n (x, a) : ℝ) / n) atTop (𝓝 (1 / 2))} = 0) ∧
      ¬ Measurable m.law ∧ ¬ AEMeasurable (fun x : Seq => m.law (tails x)) coin := by
  obtain ⟨g, hg, -⟩ := HatChoice.exists_isChoice fun _ => false
  refine ⟨⟨g, hg⟩, fun g hg m hm => ?_⟩
  have key : ∀ m : Model, m.NoSignalling → CofinitelyWinning m → m.NoSignalling ∧
      (∀ x, ∀ᵐ a ∂m.law (tails x), {k | a k ≠ x k}.Finite) ∧
      (∀ x, m.law (tails x)
        {a | Tendsto (fun n : ℕ => (numWinners n (x, a) : ℝ) / n) atTop (𝓝 (1 / 2))} = 0) ∧
      ¬ Measurable m.law ∧ ¬ AEMeasurable (fun x : Seq => m.law (tails x)) coin :=
    fun m h1 h2 => ⟨h1, h2, h2.not_half, h2.not_measurable h1.tail, h2.not_aemeasurable h1.tail⟩
  rcases hm with rfl | rfl
  · exact key _ (dModel_noSignalling g) (dModel_cofinitelyWinning hg)
  · exact key _ (eModel_noSignalling g) (eModel_cofinitelyWinning hg)

/-- The probability that player `k` wins on the hats `x`. -/
noncomputable def winProb (m : Model) (k : ℕ) (x : Seq) : ℝ≥0∞ := m.law (tails x) {a | a k = x k}

/-- Player 0 wins with probability exactly `1/2` on every hat assignment, under `d` and `e`. -/
theorem winProb_zero (g : Seq → Seq) (x : Seq) :
    winProb (dModel g) 0 x = 2⁻¹ ∧ winProb (eModel g) 0 x = 2⁻¹ := by
  refine ⟨dModel_player_zero g _ _, ?_⟩
  unfold winProb
  rw [eModel_output]
  simp

theorem winProb_d (g : Seq → Seq) {k : ℕ} (hk : 1 ≤ k) (x : Seq) : winProb (dModel g) k x =
    if HatChoice.guess g k (HatChoice.seen x k) = x k then 1 else 0 :=
  dModel_player_succ g _ hk _

theorem winProb_e (g : Seq → Seq) (k : ℕ) (x : Seq) : winProb (eModel g) k x =
    if HatChoice.guess g k (HatChoice.seen x k) = x k then 1 - 2⁻¹ ^ (k + 1) else 2⁻¹ ^ (k + 1) :=
  eModel_output g _ k _

lemma fair_eq_coin : HatChoice.fair = coin := by
  have : HatChoice.coin = fair := by unfold HatChoice.coin fair; exact smul_add _ _ _
  unfold HatChoice.fair coin
  rw [this]

/-- **Player by player, line 148.** For every choice strategy there are infinitely many players
`k` whose winning probability, under `d` and under `e`, is not an almost-everywhere measurable
function of the hats. -/
theorem winProb_not_aemeasurable {g : Seq → Seq} (hg : HatChoice.IsChoice g) (n : ℕ) :
    ∃ k, n ≤ k ∧ ¬ AEMeasurable (winProb (dModel g) k) coin ∧
      ¬ AEMeasurable (winProb (eModel g) k) coin := by
  obtain ⟨k, hk, hne⟩ := HatChoice.win_event_not_nullMeasurable hg (n + 1)
  rw [fair_eq_coin] at hne
  have hk1 : 1 ≤ k := by omega
  refine ⟨k, by omega, fun h => hne ?_, fun h => hne ?_⟩
  · have h2 := h.nullMeasurableSet_preimage (measurableSet_singleton 1)
    convert h2 using 1
    ext x
    simp only [Set.mem_preimage, winProb_d g hk1, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    split_ifs with h3 <;> simp [h3]
  · have h2 := h.nullMeasurableSet_preimage (measurableSet_singleton (1 - 2⁻¹ ^ (k + 1)))
    convert h2 using 1
    ext x
    simp only [Set.mem_preimage, winProb_e g k, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    split_ifs with h3
    · simp [h3]
    · simp [h3, (half_pow_lt hk1).ne]

/-- **"Infinitely many" cannot be replaced by "all `k ≥ 1`" for an arbitrary choice.** For every
`N` some choice strategy makes the winning probabilities of all players `k < N`, under `d` and
under `e`, measurable functions of the hats. -/
theorem winProb_measurable_below (N : ℕ) : ∃ g, HatChoice.IsChoice g ∧ ∀ k < N,
    Measurable (winProb (dModel g) k) ∧ Measurable (winProb (eModel g) k) := by
  obtain ⟨g₀, hg₀, -⟩ := HatChoice.exists_isChoice fun _ => false
  let g : Seq → Seq := fun x k => if k < N then false else g₀ x k
  have hg : HatChoice.IsChoice g := by
    refine ⟨fun x => HatChoice.tail_equivalence.trans ⟨N, fun j hj => ?_⟩ (hg₀.mem x),
      fun x y h => ?_⟩
    · have : ¬ j < N := by omega
      simp [g, this]
    · funext k
      simp only [g, hg₀.const x y h]
  refine ⟨g, hg, fun k hk => ?_⟩
  have hguess (x : Seq) : HatChoice.guess g k (HatChoice.seen x k) = false := by
    simp [HatChoice.guess, g, hk]
  have hs : MeasurableSet {x : Seq | false = x k} := by
    have := measurableSet_out k false
    simpa only [eq_comm] using this
  constructor
  · rcases Nat.eq_zero_or_pos k with rfl | h1
    · have : winProb (dModel g) 0 = fun _ => 2⁻¹ := funext fun x => (winProb_zero g x).1
      rw [this]; exact measurable_const
    · have : winProb (dModel g) k = fun x => if false = x k then 1 else 0 := by
        funext x; rw [winProb_d g h1, hguess]
      rw [this]; exact Measurable.ite hs measurable_const measurable_const
  · have : winProb (eModel g) k =
        fun x => if false = x k then 1 - 2⁻¹ ^ (k + 1) else 2⁻¹ ^ (k + 1) := by
      funext x; rw [winProb_e g k, hguess]
    rw [this]; exact Measurable.ite hs measurable_const measurable_const

/-- A concrete case, on every joint input: under `e`, player 2 gives `g`'s output with
probability `7/8`. -/
theorem eModel_player_two (g : Seq → Seq) (u : ℕ → Seq) :
    (eModel g).law u {a | a 2 = HatChoice.guess g 2 (u 2)} = 7 / 8 := by
  rw [eModel_output, ite_eq_left rfl]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness),
    ENNReal.toReal_sub_of_le (pow_le_one' (by simp) _) (by simp)]
  norm_num

end HatMixed

#print axioms HatMixed.dModel_noSignalling
#print axioms HatMixed.eModel_noSignalling
#print axioms HatMixed.dModel_player_zero
#print axioms HatMixed.dModel_player_succ
#print axioms HatMixed.eModel_output
#print axioms HatMixed.eModel_genuine
#print axioms HatMixed.mixed_models
#print axioms HatMixed.winProb_zero
#print axioms HatMixed.winProb_not_aemeasurable
#print axioms HatMixed.winProb_measurable_below
#print axioms HatMixed.eModel_player_two
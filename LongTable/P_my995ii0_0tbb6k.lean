import LongTable.P_my984gzr_7yk627

/-!
The one-half limit for bounded mutual cliques needs no-signalling only for pairs of players.
The proofs are those of the two imported files with the finite sets restricted to two members.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R3.H3L.Pair

open R3.H3

variable {V : Type*}

/-- Pair no-signalling, in the almost-everywhere form: for every set `F` of at most two players,
flipping a hat that no member of `F` sees does not change the joint law of their guesses. -/
def FlipNoSig2 (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool)) : Prop :=
  ∀ (F : Finset V), F.card ≤ 2 → ∀ i ∈ F, Unseen sees F i →
    ∀ᵐ x ∂hats V, (κ (flip1 i x)).map F.restrict = (κ x).map F.restrict

/-- Sight symmetry on sets of at most two players. -/
def SightSym2 (sees : V → V → Prop) (μ : Measure (V → Bool)) : Prop :=
  ∀ (F : Finset V), F.card ≤ 2 → ∀ i ∈ F, Unseen sees F i →
    (μ.map (flip1 i)).map F.restrict = μ.map F.restrict

/-- **Flip symmetry.** The law of the pattern of winners is sight-symmetric. -/
theorem winLaw_sightSym_pair {sees : V → V → Prop} (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ]
    (h : FlipNoSig2 sees κ) : SightSym2 sees (winLaw κ) := by
  intro F hF i hiF hi
  ext T hT
  have mr := measurable_restr F
  have mf := measurable_flip1 (V := V) i
  rw [Measure.map_apply mr hT, Measure.map_apply mf (mr hT), Measure.map_apply mr hT, winLaw,
    Measure.map_apply measurable_wins (mf (mr hT)), Measure.map_apply measurable_wins (mr hT), play,
    Measure.compProd_apply (measurable_wins (mf (mr hT))),
    Measure.compProd_apply (measurable_wins (mr hT))]
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ) (measurable_wins (mr hT))
  conv_rhs => rw [← hats_map_flip1 i]
  rw [lintegral_map hm mf]
  refine lintegral_congr_ae ?_
  filter_upwards [h F hF i hiF hi] with x hx
  let T' : Set (F → Bool) := {c | F.restrict (flip1 i fun k =>
    if hk : k ∈ F then decide (c ⟨k, hk⟩ = x k) else false) ∈ T}
  have hT' : MeasurableSet T' := (Set.toFinite T').measurableSet
  have e1 : Prod.mk x ⁻¹' (wins ⁻¹' (flip1 i ⁻¹' (F.restrict ⁻¹' T))) = F.restrict ⁻¹' T' := by
    ext a
    simp only [Set.mem_preimage, T', Set.mem_ofPred_eq]
    have : F.restrict (flip1 i (wins (x, a))) = F.restrict (flip1 i fun k =>
        if hk : k ∈ F then decide (F.restrict a ⟨k, hk⟩ = x k) else false) := by
      funext k
      by_cases hk : k.1 = i
      · simp [flip1, wins, hiF, hk]
      · simp only [Finset.restrict, flip1, wins, hk, k.2, ite_false, dite_true]
        congr
    rw [this]
  have e2 : Prod.mk (flip1 i x) ⁻¹' (wins ⁻¹' (F.restrict ⁻¹' T)) =
      Prod.mk x ⁻¹' (wins ⁻¹' (flip1 i ⁻¹' (F.restrict ⁻¹' T))) := by
    ext a; simp only [Set.mem_preimage, wins_flip1]
  rw [e2, e1, ← Measure.map_apply mr hT', ← Measure.map_apply mr hT', hx]

/-- Players who do not both see each other have uncorrelated results. -/
lemma sgn_orthogonal_pair {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) {μ : Measure (V → Bool)}
    (h : SightSym2 sees μ) {i j : V} (hij : i ≠ j) (hn : ¬ (sees i j ∧ sees j i)) :
    ∫ w, sgn i w * sgn j w ∂μ = 0 := by
  wlog hji : ¬ sees j i generalizing i j
  · have := this hij.symm (fun h => hn h.symm) (fun h' => hn ⟨h', not_not.1 hji⟩)
    simpa [mul_comm] using this
  let F : Finset V := {i, j}
  let g : (F → Bool) → ℝ := fun c => (if c ⟨i, by simp [F]⟩ then 1 else -1) *
    if c ⟨j, by simp [F]⟩ then 1 else -1
  have mg : Measurable g := measurable_of_countable _
  have hg (w : V → Bool) : g (F.restrict w) = sgn i w * sgn j w := rfl
  have e := h F (Finset.card_insert_le _ _) i (by simp [F]) (by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hirr _
    · rw [Finset.mem_singleton.1 ha]; exact hji)
  have e2 := congrArg (fun m : Measure (F → Bool) => ∫ c, g c ∂m) e
  rw [integral_map (measurable_restr F).aemeasurable mg.aestronglyMeasurable,
    integral_map (measurable_restr F).aemeasurable mg.aestronglyMeasurable,
    integral_map (f := fun w => g (F.restrict w)) (measurable_flip1 i).aemeasurable
      (mg.comp (measurable_restr F)).aestronglyMeasurable] at e2
  simp only [hg, sgn_flip1, ite_true, hij.symm, ite_false, neg_mul, integral_neg] at e2
  linarith

/-- **Almost sure limit under a clique bound**, for a sight-symmetric law of win patterns. -/
theorem score_average_tendsto_pair {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (k : ℕ)
    (hk : ∀ C : Finset V, MutualClique sees C → C.card ≤ k) (μ : Measure (V → Bool))
    [IsProbabilityMeasure μ] (h : SightSym2 sees μ) (u : ℕ → V) (hu : Function.Injective u) :
    ∀ᵐ w ∂μ, Tendsto (fun n : ℕ => (∑ m ∈ Finset.range n, sgn (u m) w) / n) atTop (𝓝 0) := by
  set S : ℕ → (V → Bool) → ℝ := fun n w => ∑ m ∈ Finset.range n, sgn (u m) w with hS
  have bound (n : ℕ) : ∫ w, S n w ^ 2 ∂μ ≤ 4 * (n : ℝ) ^ (2 - 2 / 2 ^ k : ℝ) := by
    have := sq_sum_le (P := μ) (sees := sees) (s := sgn) measurable_sgn abs_sgn
      (fun i j hij hn => sgn_orthogonal_pair hirr h hij hn) k ((Finset.range n).image u)
      fun C _ hC => hk C hC
    rw [Finset.card_image_of_injective _ hu, Finset.card_range] at this
    simpa [hS, Finset.sum_image fun a _ b _ hab => hu hab] using this
  let N : ℕ → ℕ := fun j => (j + 1) ^ 2 ^ k
  have mS (n : ℕ) : Measurable (S n) := Finset.measurable_fun_sum _ fun m _ => measurable_sgn _
  have iS (n : ℕ) : Integrable (fun w => S n w ^ 2) μ := by
    refine Integrable.of_bound (C := (n : ℝ) ^ 2) ((mS n).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
    simp [abs_sgn]
  have b2 (j : ℕ) : ∫ w, (S (N j) w / N j) ^ 2 ∂μ ≤ 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
    simp_rw [div_pow]
    rw [integral_div]
    have hp : (0 : ℝ) < (N j : ℝ) := by simp only [N]; positivity
    rw [div_le_iff₀ (by positivity)]
    refine (bound _).trans (le_of_eq ?_)
    rw [mul_assoc]
    congr 1
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hNj : (N j : ℝ) = ((j : ℝ) + 1) ^ ((2 : ℝ) ^ k) := by
      simp only [N]; push_cast
      rw [← Real.rpow_natCast]; push_cast; rfl
    have h2 : ((j : ℝ) + 1) ^ 2 = (N j : ℝ) ^ (2 / 2 ^ k : ℝ) := by
      rw [hNj, ← Real.rpow_mul hj.le, mul_div_cancel₀ _ (by positivity), Real.rpow_two]
    rw [h2, Real.rpow_sub hp, Real.rpow_two]
    field_simp
  have summ : ∑' j, ∫⁻ w, ENNReal.ofReal ((S (N j) w / N j) ^ 2) ∂μ ≠ ∞ := by
    have i2 (j : ℕ) : Integrable (fun w => (S (N j) w / N j) ^ 2) μ := by
      simp_rw [div_pow]; exact (iS _).div_const _
    have hs : Summable fun j : ℕ => 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      exact (by simpa using this : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2).mul_left 4
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (i2 j) (ae_of_all _ fun w => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (b2 j)
  have mT (j : ℕ) : Measurable fun w => ENNReal.ofReal ((S (N j) w / N j) ^ 2) :=
    (((mS _).div_const _).pow_const 2).ennreal_ofReal
  rw [← lintegral_tsum fun j => (mT j).aemeasurable] at summ
  filter_upwards [ae_lt_top (Measurable.tsum mT) summ] with w hw
  have t0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hw.ne
  have t1 : Tendsto (fun j => (S (N j) w / N j) ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t0
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have t2 : Tendsto (fun j => S (N j) w / N j) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp t1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
  refine average_of_powers (S := fun n => S n w) (fun n => ?_) (2 ^ k) (by positivity) t2
  simp [hS, Finset.sum_range_succ, abs_sgn]

/-- **The one-half limit under pair no-signalling.** -/
theorem share_tendsto_half_pair {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (k : ℕ)
    (hk : ∀ C : Finset V, MutualClique sees C → C.card ≤ k) (κ : Kernel (V → Bool) (V → Bool))
    [IsMarkovKernel κ] (h : FlipNoSig2 sees κ) (u : ℕ → V) (hu : Function.Injective u) :
    ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have := score_average_tendsto_pair hirr k hk (winLaw κ) (winLaw_sightSym_pair κ h) u hu
  filter_upwards [ae_of_ae_map measurable_wins.aemeasurable this] with p hp
  exact share_of_score hp

/-- The full condition implies the pair condition, so the hypotheses are satisfiable whenever
those of the full theorem are. -/
lemma of_flipNoSig {sees : V → V → Prop} {κ : Kernel (V → Bool) (V → Bool)}
    (h : FlipNoSig sees κ) : FlipNoSig2 sees κ := fun F _ i hi hu => h F i hi hu

/-- Non-vacuity: for every sight relation there is a model with the pair condition. -/
theorem hypotheses_satisfiable (sees : V → V → Prop) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ FlipNoSig2 sees κ := by
  obtain ⟨κ, hm, hκ⟩ := exists_noSig sees
  exact ⟨κ, hm, of_flipNoSig hκ.1.flip⟩

end R3.H3L.Pair

#print axioms R3.H3L.Pair.share_tendsto_half_pair
#print axioms R3.H3L.Pair.hypotheses_satisfiable
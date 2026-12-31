import LongTable.P_my9aiipa_e75t5x
import Mathlib.Probability.BorelCantelli

/-!
Block families: when the share of winners has no limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical

namespace R4.H4L.Blocks

open R3.H3 HatGame

variable (b : ℕ → ℕ) (hb : ∀ k, 0 < b k)

/-! ### Divergence -/

/-- If, along `j`, a positive fraction of the first `m j` players were all added with one common
result `σ j = ±1`, and both results occur again and again, then the average has no limit. -/
lemma no_limit_of_jumps (A : ℕ → ℝ) (n m : ℕ → ℕ) (σ : ℕ → Bool) (c : ℝ) (hc : 0 < c)
    (hn : Tendsto n atTop atTop) (hnm : ∀ j, n j ≤ m j)
    (hfrac : ∀ j, c * m j ≤ (m j : ℝ) - n j)
    (hjump : ∀ j, A (m j) = A (n j) + ((m j : ℝ) - n j) * sg (σ j))
    (hboth : ∀ v J, ∃ j ≥ J, σ j = v) :
    ¬ ∃ L, Tendsto (fun k : ℕ => A k / k) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono hnm hn
  have a := hL.comp hm
  have d := a.sub (hL.comp hn)
  rw [sub_self] at d
  have close : ∀ᶠ j in atTop, |sg (σ j) - L| < 1 := by
    have s1 : ∀ᶠ j in atTop, |A (m j) / m j - A (n j) / n j| < c / 2 := by
      filter_upwards [d.eventually (Metric.ball_mem_nhds 0 (half_pos hc))] with j hj
      simpa [Real.dist_eq] using hj
    have s2 : ∀ᶠ j in atTop, |A (n j) / n j - L| < 1 / 2 := by
      filter_upwards [(hL.comp hn).eventually (Metric.ball_mem_nhds L (by norm_num : (0:ℝ) < 1/2))]
        with j hj
      simpa [Real.dist_eq] using hj
    filter_upwards [s1, s2, hn.eventually (eventually_gt_atTop 0)] with j h1 h2 h3
    have n0 : (0 : ℝ) < n j := by exact_mod_cast h3
    have m0 : (0 : ℝ) < m j := by exact_mod_cast lt_of_lt_of_le h3 (hnm j)
    set ρ : ℝ := ((m j : ℝ) - n j) / m j with hρ
    have cρ : c ≤ ρ := by rw [hρ, le_div_iff₀ m0]; exact hfrac j
    have e : A (m j) / m j - A (n j) / n j = ρ * (sg (σ j) - A (n j) / n j) := by
      rw [hjump j, hρ]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (lt_of_lt_of_le hc cρ)] at h1
    have h4 : |sg (σ j) - A (n j) / n j| < 1 / 2 := by
      by_contra h5
      have := mul_le_mul cρ (not_lt.1 h5) (by norm_num) (le_trans hc.le cρ)
      linarith
    have := abs_sub_le (sg (σ j)) (A (n j) / n j) L
    linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.1 close
  obtain ⟨j, hj, e1⟩ := hboth true J
  obtain ⟨i, hi, e0⟩ := hboth false J
  have h1 := hJ j hj
  have h0 := hJ i hi
  rw [e1, abs_lt] at h1
  rw [e0, abs_lt] at h0
  simp only [sg, ite_true, Bool.false_eq_true, ite_false] at h1 h0
  linarith [h1.2, h0.1]

lemma coin_cylinder (A : Finset ℕ) (v : Bool) :
    coin {c | ∀ k ∈ A, c k = v} = 2⁻¹ ^ A.card := by
  have e : {c : ℕ → Bool | ∀ k ∈ A, c k = v} = (A : Set ℕ).pi fun _ => {v} := by
    ext c; simp [Set.mem_pi]
  have : fair {v} = 2⁻¹ := by cases v <;> simp [fair_apply]
  rw [e, coin, Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _]
  simp [this]

/-- Along distinct coordinates both colours occur again and again. -/
lemma ae_both (k : ℕ → ℕ) (hk : StrictMono k) :
    ∀ᵐ c ∂coin, ∀ (v : Bool) (J : ℕ), ∃ j ≥ J, c (k j) = v := by
  refine ae_all_iff.2 fun v => ae_all_iff.2 fun J => ?_
  rw [ae_iff]
  have le (N : ℕ) : coin {c | ¬ ∃ j ≥ J, c (k j) = v} ≤ 2⁻¹ ^ N := by
    have h : {c : ℕ → Bool | ¬ ∃ j ≥ J, c (k j) = v} ⊆
        {c | ∀ i ∈ (Finset.Ico J (J + N)).image k, c i = !v} := by
      intro c hc i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      have : c (k j) ≠ v := fun e => hc ⟨j, (Finset.mem_Ico.1 hj).1, e⟩
      revert this; cases c (k j) <;> cases v <;> simp
    refine (measure_mono h).trans (le_of_eq ?_)
    rw [coin_cylinder, Finset.card_image_of_injective _ hk.injective, Nat.card_Ico,
      Nat.add_sub_cancel_left]
  have t := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2⁻¹ : ℝ≥0∞) < 1 by simp)
  exact le_antisymm (ge_of_tendsto' t le) bot_le

/-- **Divergence.** If infinitely often a block holds at least the fraction `c > 0` of all players
up to its end, then almost surely the share of winners has no limit. -/
theorem no_limit_of_fraction (c : ℝ) (hc : 0 < c)
    (h : ∃ᶠ k in atTop, c * start b (k + 1) ≤ b k) :
    ∀ᵐ x ∂hats ℕ, ¬ ∃ L, Tendsto (share b hb x) atTop (𝓝 L) := by
  obtain ⟨k, hk, hp⟩ := extraction_of_frequently_atTop h
  have main : ∀ᵐ d ∂coin, ¬ ∃ L, Tendsto (fun n : ℕ => T b hb d n / n) atTop (𝓝 L) := by
    filter_upwards [ae_both k hk] with d hd
    have e (j : ℕ) : ((start b (k j + 1) : ℝ) - start b (k j)) = b (k j) := by
      rw [start_succ]; push_cast; ring
    refine no_limit_of_jumps (T b hb d) (fun j => start b (k j)) (fun j => start b (k j + 1))
      (fun j => d (k j)) c hc ?_ (fun j => start_mono b (Nat.le_succ _)) (fun j => ?_)
      (fun j => ?_) hd
    · exact tendsto_atTop_mono (fun j => le_trans (hk.id_le j) (le_start b hb _)) tendsto_id
    · rw [e]; exact hp j
    · rw [e, T_start, T_start, Finset.sum_range_succ]
  filter_upwards [ae_hats b hb main] with x hx
  rintro ⟨L, hL⟩
  exact hx ⟨_, T_tendsto_of b hb x hL⟩

/-! ## Blocks that are small against the past but give no limit -/

/-- The number of equal blocks in stage `M`. -/
def rep (M : ℕ) : ℕ := Nat.log 2 (M + 1) + 1

lemma rep_pos (M : ℕ) : 0 < rep M := Nat.succ_pos _

lemma rep_mono : Monotone rep := fun _ _ h =>
  Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right h 1)) 1

/-- Block `k` of stage `M` has `2^M` players, and stage `M` has `rep M` blocks. -/
noncomputable def slowSize (k : ℕ) : ℕ := 2 ^ blk rep rep_pos k

lemma slowSize_pos (k : ℕ) : 0 < slowSize k := pow_pos two_pos _

/-- The number of players before stage `M`. -/
noncomputable def before (M : ℕ) : ℕ := start slowSize (start rep M)

lemma sum_stage (g : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (start rep M), g (blk rep rep_pos k) =
      ∑ m ∈ Finset.range M, (rep m : ℝ) * g m := sum_blocks rep rep_pos g M

lemma before_eq (M : ℕ) : (before M : ℝ) = ∑ m ∈ Finset.range M, (rep m : ℝ) * 2 ^ m := by
  rw [before, start, Nat.cast_sum, ← sum_stage (fun m => (2 : ℝ) ^ m)]
  simp [slowSize]

lemma before_succ (M : ℕ) : (before (M + 1) : ℝ) = before M + rep M * 2 ^ M := by
  rw [before_eq, before_eq, Finset.sum_range_succ]

lemma before_le (M : ℕ) : (before M : ℝ) ≤ rep M * 2 ^ M := by
  have h (M : ℕ) : ∑ m ∈ Finset.range M, (2 : ℝ) ^ m ≤ 2 ^ M := by
    rw [geom_sum_eq (by norm_num)]; norm_num
  rw [before_eq]
  refine le_trans (Finset.sum_le_sum fun m hm => ?_)
    (le_of_eq (Finset.mul_sum (Finset.range M) (fun m => (2 : ℝ) ^ m) (rep M : ℝ)).symm |>.trans
      (mul_le_mul_of_nonneg_left (h M) (Nat.cast_nonneg _)))
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast rep_mono (Finset.mem_range.1 hm).le) (by positivity)

/-- Infinitely many stages are won entirely, and infinitely many are lost entirely. -/
lemma ae_stages : ∀ᵐ c ∂coin, ∀ v : Bool, ∃ᶠ M in atTop, ∀ k ∈ block rep M, c k = v := by
  refine ae_all_iff.2 fun v => ?_
  let E : ℕ → Set (ℕ → Bool) := fun M => {c | ∀ k ∈ block rep M, c k = v}
  have mE (M : ℕ) : MeasurableSet (E M) := by
    have : E M = ⋂ k ∈ block rep M, (fun c : ℕ → Bool => c k) ⁻¹' {v} := by ext; simp [E]
    rw [this]
    exact (block rep M).measurableSet_biInter fun k _ =>
      measurable_pi_apply k (measurableSet_singleton v)
  have hE (M : ℕ) : coin (E M) = 2⁻¹ ^ rep M := by
    rw [coin_cylinder, block, Nat.card_Ico, start_succ, Nat.add_sub_cancel_left]
  have ind : iIndepSet E coin := by
    refine (iIndepSet_iff_meas_biInter mE).2 fun s => ?_
    have disj : (s : Set ℕ).PairwiseDisjoint (block rep) := fun a _ d _ had => by
      refine Finset.disjoint_left.2 fun k h1 h2 => had ?_
      exact (blk_eq rep rep_pos ((mem_block rep).1 h1).1 ((mem_block rep).1 h1).2).symm.trans
        (blk_eq rep rep_pos ((mem_block rep).1 h2).1 ((mem_block rep).1 h2).2)
    have : ⋂ M ∈ s, E M = {c | ∀ k ∈ s.biUnion (block rep), c k = v} := by
      ext c
      simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_biUnion]
      exact ⟨fun h k ⟨M, hM, hk⟩ => h M hM k hk, fun h M hM k hk => h k ⟨M, hM, hk⟩⟩
    rw [this, coin_cylinder, Finset.card_biUnion disj, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun M _ => ?_
    rw [hE, block, Nat.card_Ico, start_succ, Nat.add_sub_cancel_left]
  have div : ∑' M, coin (E M) = ∞ := by
    have low (M : ℕ) : ENNReal.ofReal (1 / 2 * (1 / ((M : ℝ) + 1))) ≤ coin (E M) := by
      have h1 : 2 ^ rep M ≤ 2 * (M + 1) := by
        rw [rep, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero M))
      have h2 : (2 : ℝ) ^ rep M ≤ 2 * ((M : ℝ) + 1) := by exact_mod_cast h1
      have h3 : (2⁻¹ : ℝ≥0∞) ^ rep M = ENNReal.ofReal ((2⁻¹ : ℝ) ^ rep M) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]
      rw [hE, h3]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_pow, div_mul_div_comm, one_mul, one_div]
      exact inv_anti₀ (by positivity) h2
    refine top_unique (le_trans ?_ (ENNReal.tsum_le_tsum low))
    have ns : ¬ Summable fun M : ℕ => 1 / 2 * (1 / ((M : ℝ) + 1)) := by
      intro h
      rw [summable_mul_left_iff (by norm_num)] at h
      have := (summable_nat_add_iff 1 (f := fun n : ℕ => 1 / (n : ℝ))).1 (by simpa using h)
      exact Real.not_summable_one_div_natCast this
    by_contra h
    have := ENNReal.summable_toReal (lt_of_not_ge h).ne
    refine ns (this.congr fun M => ?_)
    exact ENNReal.toReal_ofReal (by positivity)
  have one := measure_limsup_eq_one mE ind div
  have ae : ∀ᵐ c ∂coin, c ∈ limsup E atTop := by
    have m : MeasurableSet (limsup E atTop) := MeasurableSet.measurableSet_limsup mE
    exact (mem_ae_iff_prob_eq_one m).2 one
  filter_upwards [ae] with c hc
  exact mem_limsup_iff_frequently_mem.1 hc

/-- **Every block negligible, and still no limit.** With the sizes `slowSize`, each block is a
vanishing fraction of the players before it, and almost surely the share of winners has no limit. -/
theorem slow_blocks_no_limit :
    Tendsto (fun k => (slowSize k : ℝ) / start slowSize k) atTop (𝓝 0) ∧
      ∀ᵐ x ∂hats ℕ, ¬ ∃ L, Tendsto (share slowSize slowSize_pos x) atTop (𝓝 L) := by
  have repT : Tendsto (fun M => (rep M : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.2 fun a => ⟨2 ^ a, fun M hM => ?_⟩)
    have h := Nat.log_mono_right (b := 2) (show 2 ^ a ≤ M + 1 by omega)
    rw [Nat.log_pow one_lt_two] at h
    exact h.trans (Nat.le_succ _)
  refine ⟨?_, ?_⟩
  · have small : Tendsto (fun M => 2 / (rep (M - 1) : ℝ)) atTop (𝓝 0) :=
      (repT.comp (tendsto_sub_atTop_nat 1)).const_div_atTop 2
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_
      (small.comp (blk_tendsto rep rep_pos))
    filter_upwards [(blk_tendsto rep rep_pos).eventually (eventually_ge_atTop 1)] with k hk
    obtain ⟨M, hM⟩ : ∃ M, blk rep rep_pos k = M + 1 := ⟨blk rep rep_pos k - 1, by omega⟩
    have h1 : (rep M : ℝ) * 2 ^ M ≤ start slowSize k := by
      have a : before (M + 1) ≤ start slowSize k :=
        start_mono _ (hM ▸ start_blk_le rep rep_pos k)
      have a' : (before (M + 1) : ℝ) ≤ start slowSize k := by exact_mod_cast a
      have := before_succ M
      have : (0 : ℝ) ≤ before M := Nat.cast_nonneg _
      linarith
    have r0 : (0 : ℝ) < rep M := by exact_mod_cast rep_pos M
    have s0 : (0 : ℝ) < start slowSize k := lt_of_lt_of_le (by positivity) h1
    simp only [Function.comp_apply, hM, Nat.add_sub_cancel, slowSize, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_le_div_iff₀ s0 r0, pow_succ]
    nlinarith
  · have main : ∀ᵐ d ∂coin,
        ¬ ∃ L, Tendsto (fun n : ℕ => T slowSize slowSize_pos d n / n) atTop (𝓝 L) := by
      filter_upwards [ae_stages] with d hd
      -- stages won or lost entirely, taken alternately
      have pick : ∀ i N : ℕ, ∃ M > N, ∀ k ∈ block rep M, d k = decide (i % 2 = 0) := by
        intro i N
        obtain ⟨M, hM, h⟩ := frequently_atTop.1 (hd (decide (i % 2 = 0))) (N + 1)
        exact ⟨M, hM, h⟩
      choose f hf1 hf2 using pick
      let M : ℕ → ℕ := fun j => Nat.rec (f 0 0) (fun i prev => f (i + 1) prev) j
      have hM : StrictMono M := strictMono_nat_of_lt_succ fun j => hf1 (j + 1) (M j)
      have hcol : ∀ j, ∀ k ∈ block rep (M j), d k = decide (j % 2 = 0) := by
        intro j
        cases j with
        | zero => exact hf2 0 0
        | succ i => exact hf2 (i + 1) (M i)
      have e (j : ℕ) : ((before (M j + 1) : ℝ) - before (M j)) = rep (M j) * 2 ^ M j := by
        rw [before_succ]; ring
      refine no_limit_of_jumps (T slowSize slowSize_pos d) (fun j => before (M j))
        (fun j => before (M j + 1)) (fun j => decide (j % 2 = 0)) (1 / 2) (by norm_num) ?_
        (fun j => start_mono _ (start_mono _ (Nat.le_succ _))) (fun j => ?_) (fun j => ?_) ?_
      · refine tendsto_atTop_mono (fun j => ?_) tendsto_id
        exact le_trans (hM.id_le j)
          (le_trans (le_start rep rep_pos _) (le_start slowSize slowSize_pos _))
      · rw [e, before_succ]
        have := before_le (M j)
        linarith
      · have stage : T slowSize slowSize_pos d (before (M j + 1)) =
            T slowSize slowSize_pos d (before (M j)) +
              (rep (M j) * 2 ^ M j) * sg (decide (j % 2 = 0)) := by
          rw [before, before, T_start, T_start, start_succ rep, Finset.sum_range_add]
          congr 1
          have : ∀ i ∈ Finset.range (rep (M j)),
              (slowSize (start rep (M j) + i) : ℝ) * sg (d (start rep (M j) + i)) =
                2 ^ M j * sg (decide (j % 2 = 0)) := by
            intro i hi
            rw [Finset.mem_range] at hi
            have mem : start rep (M j) + i ∈ block rep (M j) :=
              (mem_block rep).2 ⟨by omega, by rw [start_succ]; omega⟩
            rw [hcol j _ mem, slowSize,
              blk_eq rep rep_pos ((mem_block rep).1 mem).1 ((mem_block rep).1 mem).2]
            push_cast; ring
          rw [Finset.sum_congr rfl this]
          simp [mul_assoc]
        rw [e]; exact stage
      · intro v J
        cases v
        · exact ⟨2 * J + 1, by omega, by simp [Nat.add_mod]⟩
        · exact ⟨2 * J, by omega, by simp⟩
    filter_upwards [ae_hats slowSize slowSize_pos main] with x hx
    rintro ⟨L, hL⟩
    exact hx ⟨_, T_tendsto_of _ _ x hL⟩

/-- Non-vacuity for the divergence theorem: sizes `2^k`. -/
theorem doubling_no_limit :
    ∀ᵐ x ∂hats ℕ, ¬ ∃ L, Tendsto (share (fun k => 2 ^ k) (fun _ => pow_pos two_pos _) x)
      atTop (𝓝 L) := by
  refine no_limit_of_fraction _ _ (1 / 2) (by norm_num) (Eventually.frequently
    (Eventually.of_forall fun k => ?_))
  have h : ∀ n : ℕ, start (fun k => 2 ^ k) n + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp [start]
    | succ n ih => rw [start_succ, pow_succ]; omega
  have := h (k + 1)
  have : (start (fun k => 2 ^ k) (k + 1) : ℝ) + 1 = 2 ^ (k + 1) := by exact_mod_cast this
  rw [pow_succ] at this
  push_cast
  linarith

end R4.H4L.Blocks

#print axioms R4.H4L.Blocks.no_limit_of_fraction
#print axioms R4.H4L.Blocks.slow_blocks_no_limit
#print axioms R4.H4L.Blocks.doubling_no_limit
import LongTable.P_my9aiipa_e75t5x

/-!
Block families: the share of winners tends to one half.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical

namespace R4.H4L.Blocks

open R3.H3 HatGame

variable (b : ℕ → ℕ) (hb : ∀ k, 0 < b k)

/-! ### Convergence -/

/-- Hoeffding plus Borel-Cantelli at the block ends. -/
lemma ae_block_ends (hsum : ∀ c : ℝ, 0 < c → Summable fun K =>
      Real.exp (-c * (start b K : ℝ) ^ 2 / ∑ k ∈ Finset.range K, (b k : ℝ) ^ 2))
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ c ∂coin, ∀ᶠ K in atTop,
      |∑ k ∈ Finset.range K, (b k : ℝ) * sg (c k)| < t * start b K := by
  have msg : Measurable sg := measurable_of_countable _
  have hind : iIndepFun (fun (k : ℕ) (c : ℕ → Bool) => (b k : ℝ) * sg (c k)) coin :=
    iIndepFun_infinitePi (P := fun _ => fair) (X := fun k d => (b k : ℝ) * sg d)
      fun k => msg.const_mul _
  have hsg (k : ℕ) : HasSubgaussianMGF (fun c : ℕ → Bool => sg (c k)) 1 coin := by
    have h0 : ∫ c, sg (c k) ∂coin = 0 := by
      have e : coin.map (fun c => c k) = fair := Measure.infinitePi_map_eval (fun _ => fair) k
      rw [← integral_map (measurable_pi_apply k).aemeasurable msg.aestronglyMeasurable, e,
        integral_fair]
      simp [sg]
    have := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := coin)
      (X := fun c => sg (c k)) (a := -1) (b := 1) (msg.comp (measurable_pi_apply k)).aemeasurable
      (ae_of_all _ fun c => by unfold sg; split_ifs <;> norm_num) h0
    have h2 : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      have : ‖(1 : ℝ) - -1‖₊ = 2 := by ext; norm_num
      rw [this]; norm_num
    rwa [h2] at this
  have tail (s : ℝ) (hs : s = 1 ∨ s = -1) (K : ℕ) :
      coin.real {c | t * start b K ≤ s * ∑ k ∈ Finset.range K, (b k : ℝ) * sg (c k)} ≤
        Real.exp (-(t ^ 2 / 2) * (start b K : ℝ) ^ 2 / ∑ k ∈ Finset.range K, (b k : ℝ) ^ 2) := by
    have hind' : iIndepFun (fun (k : ℕ) (c : ℕ → Bool) => s * ((b k : ℝ) * sg (c k))) coin :=
      hind.comp (fun _ y => s * y) fun _ => measurable_const_mul s
    have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind'
      (c := fun k => ⟨s ^ 2, sq_nonneg s⟩ * (⟨(b k : ℝ) ^ 2, sq_nonneg _⟩ * 1))
      (s := Finset.range K) (fun k _ => ((hsg k).const_mul (b k : ℝ)).const_mul s)
      (ε := t * start b K) (by positivity)
    simp only [← Finset.mul_sum] at this
    have s2 : s ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
    have hc : ∀ k ∈ Finset.range K,
        (⟨s ^ 2, sq_nonneg s⟩ * (⟨(b k : ℝ) ^ 2, sq_nonneg _⟩ * 1) : ℝ≥0) = (b k : ℝ≥0) ^ 2 := by
      intro k _
      refine NNReal.eq ?_
      change s ^ 2 * ((b k : ℝ) ^ 2 * 1) = (b k : ℝ) ^ 2
      rw [s2, one_mul, mul_one]
    rw [Finset.sum_congr rfl hc] at this
    push_cast at this
    refine this.trans (le_of_eq ?_)
    congr 1
    ring
  have bc (s : ℝ) (hs : s = 1 ∨ s = -1) : ∀ᵐ c ∂coin, ∀ᶠ K in atTop,
      ¬ t * start b K ≤ s * ∑ k ∈ Finset.range K, (b k : ℝ) * sg (c k) := by
    have fin : ∑' K : ℕ, coin {c : ℕ → Bool |
        t * start b K ≤ s * ∑ k ∈ Finset.range K, (b k : ℝ) * sg (c k)} ≠ ∞ := by
      refine ne_top_of_le_ne_top (hsum (t ^ 2 / 2) (by positivity)).tsum_ofReal_ne_top
        (ENNReal.tsum_le_tsum fun K => ?_)
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (tail s hs K)
    filter_upwards [ae_eventually_notMem fin] with c hc
    exact hc.mono fun K hK h => hK h
  filter_upwards [bc 1 (Or.inl rfl), bc (-1) (Or.inr rfl)] with c h1 h2
  filter_upwards [h1, h2] with K a d
  rw [abs_lt]
  constructor <;> linarith

include hb in
/-- The summability condition forces every block to be small against the players before it. -/
lemma ratio_tendsto_zero (hsum : ∀ c : ℝ, 0 < c → Summable fun K =>
      Real.exp (-c * (start b K : ℝ) ^ 2 / ∑ k ∈ Finset.range K, (b k : ℝ) ^ 2)) :
    Tendsto (fun K => (b K : ℝ) / start b K) atTop (𝓝 0) := by
  have r : Tendsto (fun K => (b K : ℝ) / start b (K + 1)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have h0 := (hsum (ε ^ 2) (by positivity)).tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (h0.eventually (gt_mem_nhds (Real.exp_pos (-1))))
    refine ⟨N, fun K hK => ?_⟩
    have h1 := Real.exp_lt_exp.1 (hN K hK)
    set Q := ∑ k ∈ Finset.range (K + 1), (b k : ℝ) ^ 2 with hQ
    set n : ℝ := (start b (K + 1) : ℝ) with hn
    have hbK : (0 : ℝ) < b K := by exact_mod_cast hb K
    have hQb : (b K : ℝ) ^ 2 ≤ Q :=
      Finset.single_le_sum (f := fun k => (b k : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.self_mem_range_succ K)
    have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQb
    have hn0 : 0 < n := by
      rw [hn]; exact_mod_cast lt_of_lt_of_le (Nat.succ_pos K) (le_start b hb (K + 1))
    rw [div_lt_iff₀ hQ0] at h1
    have h2 : (b K : ℝ) ^ 2 < (ε * n) ^ 2 := by nlinarith
    have h3 : (b K : ℝ) < ε * n := lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn0]
    exact h3
  have := r.div (r.const_sub 1) (by norm_num)
  rw [sub_zero, zero_div] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have h1 : (0 : ℝ) < start b K := by exact_mod_cast lt_of_lt_of_le hK (le_start b hb K)
  have h2 : (0 : ℝ) < b K := by exact_mod_cast hb K
  have h3 : (start b (K + 1) : ℝ) = start b K + b K := by exact_mod_cast start_succ b K
  have h4 : (start b K : ℝ) + b K ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [h3, one_sub_div h4, add_sub_cancel_right, div_div_div_cancel_right₀ h4]

/-- **Convergence.** If `exp(-c n_K² / ∑_{k<K} b_k²)` is summable for every `c > 0`, the share of
winners tends to `1/2` almost surely. -/
theorem share_tendsto_half_of_summable (hsum : ∀ c : ℝ, 0 < c → Summable fun K =>
      Real.exp (-c * (start b K : ℝ) ^ 2 / ∑ k ∈ Finset.range K, (b k : ℝ) ^ 2)) :
    ∀ᵐ x ∂hats ℕ, Tendsto (share b hb x) atTop (𝓝 (1 / 2)) := by
  have main : ∀ᵐ c ∂coin, Tendsto (fun n : ℕ => T b hb c n / n) atTop (𝓝 0) := by
    have h : ∀ᵐ c ∂coin, ∀ j : ℕ, ∀ᶠ K in atTop,
        |∑ k ∈ Finset.range K, (b k : ℝ) * sg (c k)| < 1 / ((j : ℝ) + 1) * start b K :=
      ae_all_iff.2 fun j => ae_block_ends b hsum (by positivity)
    filter_upwards [h] with c hc
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    have e1 := (blk_tendsto b hb).eventually (hc j)
    have e2 := (blk_tendsto b hb).eventually
      ((ratio_tendsto_zero b hb hsum).eventually (gt_mem_nhds (half_pos hε)))
    have e3 := (blk_tendsto b hb).eventually (eventually_gt_atTop 0)
    filter_upwards [e1, e2, e3, eventually_gt_atTop 0] with n h1 h2 h3 hn
    set K := blk b hb n with hK
    have lo : start b K ≤ n := start_blk_le b hb n
    have hi : n < start b (K + 1) := lt_start_blk b hb n
    rw [start_succ] at hi
    have hs : (0 : ℝ) < start b K := by exact_mod_cast lt_of_lt_of_le h3 (le_start b hb K)
    have rest : |T b hb c n - ∑ k ∈ Finset.range K, (b k : ℝ) * sg (c k)| ≤ b K := by
      rw [← T_start b hb c K, T, T, ← Finset.sum_range_add_sum_Ico _ lo, add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ d : Bool, |sg d| = 1 := fun d => by unfold sg; split_ifs <;> simp
      simp only [this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact_mod_cast (show n - start b K ≤ b K by omega)
    have tb : |T b hb c n| ≤ |∑ k ∈ Finset.range K, (b k : ℝ) * sg (c k)| + b K := by
      have := abs_sub_abs_le_abs_sub (T b hb c n) (∑ k ∈ Finset.range K, (b k : ℝ) * sg (c k))
      linarith
    rw [div_lt_iff₀ hs] at h2
    have nR : (start b K : ℝ) ≤ n := by exact_mod_cast lo
    have n0 : (0 : ℝ) < n := by positivity
    rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ n0]
    have h4 : 1 / ((j : ℝ) + 1) * start b K ≤ ε / 2 * start b K :=
      mul_le_mul_of_nonneg_right hj.le hs.le
    have h5 : ε * start b K ≤ ε * n := mul_le_mul_of_nonneg_left nR hε.le
    linarith
  filter_upwards [ae_hats b hb main] with x hx
  simpa using share_tendsto_of b hb x hx

/-- **Polynomial block sizes.** If `c₁(k+1)^p ≤ b_k ≤ c₂(k+1)^p` with `p ≥ 0` and `c₁ > 0`, the
share tends to `1/2` almost surely. -/
theorem share_tendsto_half_of_polynomial (p c₁ c₂ : ℝ) (hp : 0 ≤ p) (h1 : 0 < c₁)
    (lo : ∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ p ≤ b k)
    (up : ∀ k : ℕ, (b k : ℝ) ≤ c₂ * ((k : ℝ) + 1) ^ p) :
    ∀ᵐ x ∂hats ℕ, Tendsto (share b hb x) atTop (𝓝 (1 / 2)) := by
  refine share_tendsto_half_of_summable b hb fun c hc => ?_
  have h2 : 0 < c₂ := by
    have a := lo 0
    have d := up 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at a d
    linarith
  set q : ℝ := c₁ / (c₂ * 2 ^ (p + 1)) with hq
  have q0 : 0 < q := by positivity
  have hs : Summable fun K : ℕ => Real.exp (-(c * q)) ^ K :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by have := mul_pos hc q0; linarith))
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  set n : ℝ := (start b K : ℝ) with hn
  set Q := ∑ k ∈ Finset.range K, (b k : ℝ) ^ 2 with hQ
  set M : ℝ := c₂ * (K : ℝ) ^ p with hM
  have K0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have M0 : 0 < M := by positivity
  have bM : ∀ k ∈ Finset.range K, (b k : ℝ) ≤ M := fun k hk => by
    rw [Finset.mem_range] at hk
    refine (up k).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) hp) h2.le)
  have nsum : n = ∑ k ∈ Finset.range K, (b k : ℝ) := by simp [hn, start]
  have QM : Q ≤ M * n := by
    rw [nsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (bM k hk) (Nat.cast_nonneg _)
  have n0 : 0 < n := by
    rw [hn]; exact_mod_cast lt_of_lt_of_le (show 0 < K by omega) (le_start b hb K)
  have Q0 : 0 < Q := by
    refine Finset.sum_pos (fun k _ => ?_) ⟨0, Finset.mem_range.2 (by omega)⟩
    have : (0 : ℝ) < b k := by exact_mod_cast hb k
    positivity
  -- the second half of the first `K` blocks already has many players
  have nlow : c₁ * ((K : ℝ) / 2) ^ (p + 1) ≤ n := by
    have half : c₁ * ((K : ℝ) / 2) ^ p * ((K - K / 2 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Ico (K / 2) K, (b k : ℝ) := by
      rw [mul_comm, ← Nat.card_Ico, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      refine le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) ?_ hp) h1.le) (lo k)
      have : K ≤ 2 * (k + 1) := by omega
      have : (K : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast this
      linarith
    have cnt : (K : ℝ) / 2 ≤ ((K - K / 2 : ℕ) : ℝ) := by
      have : K ≤ 2 * (K - K / 2) := by omega
      have : (K : ℝ) ≤ 2 * ((K - K / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc c₁ * ((K : ℝ) / 2) ^ (p + 1) = c₁ * ((K : ℝ) / 2) ^ p * ((K : ℝ) / 2) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
      _ ≤ c₁ * ((K : ℝ) / 2) ^ p * ((K - K / 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left cnt (by positivity)
      _ ≤ _ := half
      _ ≤ n := by
          rw [nsum]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) fun _ _ _ => Nat.cast_nonneg _
  have e : (K : ℝ) * q * M = c₁ * ((K : ℝ) / 2) ^ (p + 1) := by
    rw [hq, hM, Real.div_rpow K0.le (by norm_num), Real.rpow_add K0, Real.rpow_one]
    field_simp
  have main : (K : ℝ) * q * Q ≤ n ^ 2 := by
    calc (K : ℝ) * q * Q ≤ (K : ℝ) * q * (M * n) := mul_le_mul_of_nonneg_left QM (by positivity)
      _ = ((K : ℝ) * q * M) * n := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_right (e ▸ nlow) n0.le
      _ = n ^ 2 := (sq n).symm
  rw [div_le_iff₀ Q0]
  have := mul_le_mul_of_nonneg_left main hc.le
  linarith

/-- **Bounded blocks.** -/
theorem share_tendsto_half_of_bounded (B : ℕ) (hB : ∀ k, b k ≤ B) :
    ∀ᵐ x ∂hats ℕ, Tendsto (share b hb x) atTop (𝓝 (1 / 2)) := by
  refine share_tendsto_half_of_polynomial b hb 0 1 B le_rfl one_pos (fun k => ?_) fun k => ?_
  · simpa using (show (1 : ℝ) ≤ b k by exact_mod_cast hb k)
  · simpa using (show (b k : ℝ) ≤ B by exact_mod_cast hB k)

/-- Non-vacuity and an instance: blocks of size two. -/
theorem pairs_tendsto_half :
    ∀ᵐ x ∂hats ℕ, Tendsto (share (fun _ => 2) (fun _ => two_pos) x) atTop (𝓝 (1 / 2)) :=
  share_tendsto_half_of_bounded _ _ 2 fun _ => le_rfl

end R4.H4L.Blocks

#print axioms R4.H4L.Blocks.share_tendsto_half_of_summable
#print axioms R4.H4L.Blocks.share_tendsto_half_of_polynomial
#print axioms R4.H4L.Blocks.share_tendsto_half_of_bounded
#print axioms R4.H4L.Blocks.pairs_tendsto_half
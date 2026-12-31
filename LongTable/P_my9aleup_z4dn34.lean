import LongTable.P_my98s5n6_x59lg2
import Mathlib.Probability.BorelCantelli

/-!
# The exact criterion for almost-sure convergence along one sequence of players

`u` is a sequence of distinct players and `sees` any sight relation. For the range of positions
`2^r ≤ m < 2^(r+1)` let `dev sees u r δ` be the supremum, over all measurable no-signalling models,
of the probability that some partial sum of the scores (`+1` win, `-1` loss) started at position
`2^r` reaches size `δ 2^r` inside that range. The share of winners tends to `1/2` almost surely in
every model iff `∑ r, dev sees u r δ` converges for every `δ > 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
open R3.H3

namespace R4.H4.Series

variable {V : Type*}

/-- Sum of the scores of the players at positions `a ≤ m < n`. -/
noncomputable def run (u : ℕ → V) (a n : ℕ) (w : V → Bool) : ℝ := ∑ m ∈ Finset.Ico a n, sgn (u m) w

/-- Some partial sum started at position `2^r` reaches size `δ 2^r` by position `2^(r+1)`. -/
def bad (u : ℕ → V) (r : ℕ) (δ : ℝ) : Set (V → Bool) :=
  {w | ∃ n ∈ Finset.Icc (2 ^ r) (2 ^ (r + 1)), δ * 2 ^ r ≤ |run u (2 ^ r) n w|}

/-- The largest probability of `bad` over all measurable no-signalling models. -/
noncomputable def dev (sees : V → V → Prop) (u : ℕ → V) (r : ℕ) (δ : ℝ) : ℝ :=
  sSup {x | ∃ κ : Kernel (V → Bool) (V → Bool),
    IsMarkovKernel κ ∧ NoSig sees κ ∧ x = (winLaw κ).real (bad u r δ)}

lemma measurable_run (u : ℕ → V) (a n : ℕ) : Measurable (run u a n) :=
  Finset.measurable_fun_sum _ fun m _ => measurable_sgn (u m)

lemma measurableSet_bad (u : ℕ → V) (r : ℕ) (δ : ℝ) : MeasurableSet (bad u r δ) := by
  have : bad u r δ = ⋃ n ∈ Finset.Icc (2 ^ r) (2 ^ (r + 1)), {w | δ * 2 ^ r ≤ |run u (2 ^ r) n w|} := by
    ext w; simp [bad]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun n _ =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_run u _ n))

lemma dev_bdd (sees : V → V → Prop) (u : ℕ → V) (r : ℕ) (δ : ℝ) :
    BddAbove {x | ∃ κ : Kernel (V → Bool) (V → Bool),
      IsMarkovKernel κ ∧ NoSig sees κ ∧ x = (winLaw κ).real (bad u r δ)} :=
  ⟨1, by rintro x ⟨κ, _, -, rfl⟩; exact measureReal_le_one⟩

lemma le_dev {sees : V → V → Prop} (κ : Kernel (V → Bool) (V → Bool)) [hm : IsMarkovKernel κ]
    (h : NoSig sees κ) (u : ℕ → V) (r : ℕ) (δ : ℝ) : (winLaw κ).real (bad u r δ) ≤ dev sees u r δ :=
  le_csSup (dev_bdd sees u r δ) ⟨κ, hm, h, rfl⟩

/-- The same for laws on win patterns: every sight-symmetric law comes from a model. -/
lemma law_le_dev {sees : V → V → Prop} (μ : Measure (V → Bool)) [IsProbabilityMeasure μ]
    (h : SightSym sees μ) (u : ℕ → V) (r : ℕ) (δ : ℝ) : μ.real (bad u r δ) ≤ dev sees u r δ := by
  obtain ⟨κ, hm, hκ, hw⟩ := (win_laws_exactly sees μ).2 h
  exact hw ▸ le_dev κ hκ u r δ

lemma dev_nonneg (sees : V → V → Prop) (u : ℕ → V) (r : ℕ) (δ : ℝ) : 0 ≤ dev sees u r δ := by
  refine Real.sSup_nonneg ?_
  rintro x ⟨κ, _, -, rfl⟩
  exact measureReal_nonneg

/-- An upper bound for every sight-symmetric law is an upper bound for `dev`. -/
lemma dev_le {sees : V → V → Prop} {u : ℕ → V} {r : ℕ} {δ B : ℝ}
    (h : ∀ μ : Measure (V → Bool), IsProbabilityMeasure μ → SightSym sees μ → μ.real (bad u r δ) ≤ B) :
    dev sees u r δ ≤ B := by
  obtain ⟨κ₀, hm₀, h₀, -⟩ := exists_noSig sees
  refine csSup_le ⟨_, κ₀, hm₀, h₀, rfl⟩ ?_
  rintro x ⟨κ, _, hκ, rfl⟩
  exact h _ inferInstance (winLaw_sightSym κ hκ.flip)

/-! ## Two deterministic facts -/

lemma abs_run_le (u : ℕ → V) (a n : ℕ) (w : V → Bool) : |run u a n w| ≤ (n - a : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_sgn])

lemma run_add (u : ℕ → V) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (w : V → Bool) :
    run u a b w + run u b c w = run u a c w := Finset.sum_Ico_consecutive _ h1 h2

lemma tendsto_of_not_bad {u : ℕ → V} {w : V → Bool}
    (h : ∀ j : ℕ, ∀ᶠ r in atTop, w ∉ bad u r (1 / ((j : ℝ) + 1))) :
    Tendsto (fun n : ℕ => run u 0 n w / n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 8 by positivity)
  set δ := 1 / ((j : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h j)
  have inc (r : ℕ) (hr : R ≤ r) (n : ℕ) (h1 : 2 ^ r ≤ n) (h2 : n ≤ 2 ^ (r + 1)) :
      |run u (2 ^ r) n w| ≤ δ * 2 ^ r := by
    by_contra hc
    exact hR r hr ⟨n, Finset.mem_Icc.2 ⟨h1, h2⟩, (not_le.1 hc).le⟩
  have pw (r : ℕ) (hr : R ≤ r) : |run u 0 (2 ^ r) w| ≤ 2 ^ R + δ * 2 ^ r := by
    induction r, hr using Nat.le_induction with
    | base =>
      have := abs_run_le u 0 (2 ^ R) w
      have h3 : (0 : ℝ) ≤ δ * 2 ^ R := by positivity
      simp only [Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat] at this
      linarith
    | succ r hr ih =>
      rw [← run_add u (Nat.zero_le (2 ^ r)) (Nat.pow_le_pow_right two_pos r.le_succ) w]
      refine (abs_add_le _ _).trans ?_
      have := inc r hr _ (Nat.pow_le_pow_right two_pos r.le_succ) le_rfl
      rw [pow_succ (2 : ℝ) r]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 ^ R / (ε / 2))
  refine ⟨max N (2 ^ R), fun n hn => ?_⟩
  have hn1 : N < n := (le_max_left _ _).trans_lt hn
  have hn2 : 2 ^ R < n := (le_max_right _ _).trans_lt hn
  have hn0 : n ≠ 0 := by omega
  have hnp : (0 : ℝ) < n := by positivity
  set r := Nat.log 2 n
  have h1 : 2 ^ r ≤ n := Nat.pow_log_le_self 2 hn0
  have h2 : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hr : R ≤ r := Nat.le_log_of_pow_le one_lt_two hn2.le
  have h3 : |run u 0 n w| ≤ 2 ^ R + 2 * δ * 2 ^ r := by
    rw [← run_add u (Nat.zero_le (2 ^ r)) h1 w]
    refine (abs_add_le _ _).trans ?_
    linarith [pw r hr, inc r hr n h1 h2.le]
  have h4 : ((2 : ℝ) ^ r) ≤ n := by exact_mod_cast h1
  have h5 : (2 : ℝ) ^ R < ε / 2 * n := by
    have h6 : (N : ℝ) < n := by exact_mod_cast hn1
    rw [div_lt_iff₀ (by positivity)] at hN
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnp, div_lt_iff₀ hnp]
  nlinarith

lemma not_bad_of_tendsto {u : ℕ → V} {w : V → Bool}
    (h : Tendsto (fun n : ℕ => run u 0 n w / n) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in atTop, w ∉ bad u r δ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop'.1 h (δ / 4) (by positivity)
  have b (n : ℕ) (hn : N < n) : |run u 0 n w| ≤ δ / 4 * n := by
    have hnp : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnp, div_lt_iff₀ hnp] at this
    exact this.le
  filter_upwards [eventually_ge_atTop N] with r hr
  rintro ⟨n, hn, hb⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
  have hNr : N < 2 ^ r := hr.trans_lt Nat.lt_two_pow_self
  have e : run u (2 ^ r) n w = run u 0 n w - run u 0 (2 ^ r) w := by
    rw [← run_add u (Nat.zero_le (2 ^ r)) h1 w]; ring
  have b1 := b n (hNr.trans_le h1)
  have b2 := b (2 ^ r) hNr
  have h3 : (n : ℝ) ≤ 2 * 2 ^ r := by
    have : n ≤ 2 * 2 ^ r := by rw [← pow_succ']; exact h2
    exact_mod_cast this
  have hp : (0 : ℝ) < 2 ^ r := by positivity
  rw [e] at hb
  have := hb.trans (abs_sub _ _)
  push_cast at b2
  nlinarith

/-- `run` and the share of winners. -/
lemma run_wins (u : ℕ → V) (n : ℕ) (p : (V → Bool) × (V → Bool)) :
    run u 0 n (wins p) = 2 * (winCount u n p : ℝ) - n := by
  have e (m : ℕ) : sgn (u m) (wins p) = 2 * (if p.2 (u m) = p.1 (u m) then 1 else 0) - 1 := by
    by_cases hp : p.2 (u m) = p.1 (u m) <;> simp [sgn, wins, hp]; norm_num
  rw [run, ← Finset.range_eq_Ico]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [winCount]

lemma run_of_share {u : ℕ → V} {p : (V → Bool) × (V → Bool)}
    (h : Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n : ℕ => run u 0 n (wins p) / n) atTop (𝓝 0) := by
  have h2 := (h.const_mul 2).sub_const 1
  norm_num at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  rw [run_wins]
  field_simp

/-! ## The criterion -/

lemma indep_events (μ : ℕ → Measure (V → Bool)) [∀ r, IsProbabilityMeasure (μ r)]
    {T : ℕ → Set (V → Bool)} (hT : ∀ r, MeasurableSet (T r)) :
    iIndepSet (fun r => {ω : ℕ → V → Bool | ω r ∈ T r}) (Measure.infinitePi μ) := by
  have ms (r : ℕ) : MeasurableSet {ω : ℕ → V → Bool | ω r ∈ T r} := measurable_pi_apply r (hT r)
  rw [iIndepSet_iff_meas_biInter ms]
  intro s
  have e1 (r : ℕ) : Measure.infinitePi μ {ω : ℕ → V → Bool | ω r ∈ T r} = μ r (T r) := by
    conv_rhs => rw [← Measure.infinitePi_map_eval μ r]
    rw [Measure.map_apply (measurable_pi_apply r) (hT r)]
    rfl
  have e2 : (⋂ r ∈ s, {ω : ℕ → V → Bool | ω r ∈ T r}) = (s : Set ℕ).pi T := by
    ext ω; simp [Set.mem_pi]
  rw [e2, Measure.infinitePi_pi _ fun r _ => hT r]
  exact Finset.prod_congr rfl fun r _ => (e1 r).symm

/-- If the series diverges for some `δ`, one model fails almost surely. -/
theorem exists_model_of_not_summable {sees : V → V → Prop} {u : ℕ → V} (hu : Function.Injective u)
    {δ : ℝ} (hδ : 0 < δ) (h : ¬ Summable fun r => dev sees u r δ) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧
      ∀ᵐ p ∂play κ, ¬ Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have pick (r : ℕ) : ∃ μ : Measure (V → Bool), IsProbabilityMeasure μ ∧ SightSym sees μ ∧
      dev sees u r δ / 2 ≤ μ.real (bad u r δ) := by
    obtain ⟨κ₀, hm₀, h₀, -⟩ := exists_noSig sees
    rcases (dev_nonneg sees u r δ).eq_or_lt with h0 | h0
    · exact ⟨winLaw κ₀, inferInstance, winLaw_sightSym κ₀ h₀.flip, by
        rw [← h0, zero_div]; exact measureReal_nonneg⟩
    · obtain ⟨x, ⟨κ, _, hκ, rfl⟩, hx⟩ :=
        exists_lt_of_lt_csSup (by exact ⟨_, κ₀, hm₀, h₀, rfl⟩) (half_lt_self h0)
      exact ⟨winLaw κ, inferInstance, winLaw_sightSym κ hκ.flip, hx.le⟩
  choose μ hP hS hμ using pick
  let b : V → ℕ := fun v => if hv : ∃ m, u m = v then Nat.log 2 hv.choose else 0
  have hb (m : ℕ) : b (u m) = Nat.log 2 m := by
    have hv : ∃ m', u m' = u m := ⟨m, rfl⟩
    have : hv.choose = m := hu hv.choose_spec
    simp only [b, hv, dite_true, this]
  have hs := join_sightSym (sees := sees) μ hS b
  have : IsProbabilityMeasure ((Measure.infinitePi μ).map (readBlock b)) :=
    ⟨by rw [Measure.map_apply (measurable_readBlock b) .univ]; simp⟩
  obtain ⟨κ, hm, hκ, hw⟩ := (win_laws_exactly sees _).2 hs
  refine ⟨κ, hm, hκ, ?_⟩
  -- the glued pattern is bad in range `r` iff the `r`-th pattern is
  have loc (r : ℕ) (ω : ℕ → V → Bool) : readBlock b ω ∈ bad u r δ ↔ ω r ∈ bad u r δ := by
    refine exists_congr fun n => and_congr_right fun hn => ?_
    have : run u (2 ^ r) n (readBlock b ω) = run u (2 ^ r) n (ω r) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      have : Nat.log 2 m = r :=
        Nat.log_eq_of_pow_le_of_lt_pow hm.1 (hm.2.trans_le (Finset.mem_Icc.1 hn).2)
      simp [sgn, readBlock, hb, this]
    rw [this]
  have ind := indep_events μ fun r => measurableSet_bad u r δ
  have e1 (r : ℕ) : Measure.infinitePi μ {ω : ℕ → V → Bool | ω r ∈ bad u r δ} = μ r (bad u r δ) := by
    conv_rhs => rw [← Measure.infinitePi_map_eval μ r]
    rw [Measure.map_apply (measurable_pi_apply r) (measurableSet_bad u r δ)]
    rfl
  have inf : ∑' r, Measure.infinitePi μ {ω : ℕ → V → Bool | ω r ∈ bad u r δ} = ∞ := by
    by_contra hc
    simp_rw [e1] at hc
    have := (ENNReal.summable_toReal hc).mul_left 2
    refine h (this.of_nonneg_of_le (fun r => dev_nonneg _ _ _ _) fun r => ?_)
    have := hμ r
    rw [Measure.real] at this
    linarith
  have bc := measure_limsup_eq_one (fun r => measurable_pi_apply r (measurableSet_bad u r δ)) ind inf
  have io : ∀ᵐ ω ∂Measure.infinitePi μ, ∃ᶠ r in atTop, readBlock b ω ∈ bad u r δ := by
    have ml : MeasurableSet (limsup (fun r => {ω : ℕ → V → Bool | ω r ∈ bad u r δ}) atTop) :=
      MeasurableSet.measurableSet_limsup fun r => measurable_pi_apply r (measurableSet_bad u r δ)
    filter_upwards [(prob_compl_eq_zero_iff ml).2 bc |> measure_eq_zero_iff_ae_notMem.1] with ω hω
    rw [Set.mem_compl_iff, not_not, mem_limsup_iff_frequently_mem] at hω
    exact hω.mono fun r hr => (loc r ω).2 hr
  have io2 : ∀ᵐ w ∂winLaw κ, ∃ᶠ r in atTop, w ∈ bad u r δ := by
    rw [hw]
    refine (ae_map_iff (measurable_readBlock b).aemeasurable ?_).2 io
    have : {w : V → Bool | ∃ᶠ r in atTop, w ∈ bad u r δ} = limsup (fun r => bad u r δ) atTop := by
      ext w; exact mem_limsup_iff_frequently_mem.symm
    rw [this]
    exact MeasurableSet.measurableSet_limsup fun r => measurableSet_bad u r δ
  filter_upwards [ae_of_ae_map measurable_wins.aemeasurable io2] with p hp ht
  exact hp (not_bad_of_tendsto (run_of_share ht) hδ)

/-- **Exact criterion for one sequence of distinct players and any sight relation.** The share of
winners among the first `n` players tends to `1/2` almost surely in every measurable no-signalling
model iff for every `δ > 0` the series `∑ r, dev sees u r δ` converges. -/
theorem almost_sure_iff_summable {sees : V → V → Prop} {u : ℕ → V} (hu : Function.Injective u) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2))) ↔
      ∀ δ : ℝ, 0 < δ → Summable fun r => dev sees u r δ := by
  constructor
  · intro h δ hδ
    by_contra hc
    obtain ⟨κ, hm, hκ, hf⟩ := exists_model_of_not_summable hu hδ hc
    obtain ⟨p, h1, h2⟩ := ((h κ hm hκ).and hf).exists
    exact h2 h1
  · intro h κ hm hκ
    have key : ∀ᵐ w ∂winLaw κ, ∀ j : ℕ, ∀ᶠ r in atTop, w ∉ bad u r (1 / ((j : ℝ) + 1)) := by
      refine ae_all_iff.2 fun j => ae_eventually_notMem ?_
      refine ne_top_of_le_ne_top (h (1 / ((j : ℝ) + 1)) (by positivity)).tsum_ofReal_ne_top
        (ENNReal.tsum_le_tsum fun r => ?_)
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (le_dev κ hκ u r _)
    filter_upwards [ae_of_ae_map measurable_wins.aemeasurable key] with p hp
    refine share_of_score ?_
    have := tendsto_of_not_bad hp
    simpa only [run, ← Finset.range_eq_Ico] using this

/-- For a fixed sequence, either every model has the limit `1/2` almost surely, or some model
almost surely does not have it. -/
theorem all_or_never {sees : V → V → Prop} {u : ℕ → V} (hu : Function.Injective u) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2))) ∨
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧
      ∀ᵐ p ∂play κ, ¬ Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  by_cases h : ∀ δ : ℝ, 0 < δ → Summable fun r => dev sees u r δ
  · exact Or.inl ((almost_sure_iff_summable hu).2 h)
  · push Not at h
    obtain ⟨δ, hδ, h⟩ := h
    exact Or.inr (exists_model_of_not_summable hu hδ h)

end R4.H4.Series

#print axioms R4.H4.Series.almost_sure_iff_summable
#print axioms R4.H4.Series.exists_model_of_not_summable
#print axioms R4.H4.Series.all_or_never
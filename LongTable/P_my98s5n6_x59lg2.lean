import LongTable.P_my984gzr_7yk627

/-!
# Joining models block by block, and one model for all scales

Sight-symmetric laws can be glued: draw one win pattern from each of countably many sight-symmetric
laws, independently, and let every player read its result from the pattern of its own block. The
result is sight-symmetric. So along one sequence of players the mean square of the share minus `1/2`
tends to `0` for every measurable no-signalling model iff it does so uniformly over all of them.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R3.H3

variable {V : Type*}

/-- The mean square of the sum of the scores over `A`. -/
noncomputable def meanSquare (κ : Kernel (V → Bool) (V → Bool)) (A : Finset V) : ℝ :=
  ∫ p, (∑ i ∈ A, sgn i (wins p)) ^ 2 ∂play κ

/-- The largest mean square over all measurable no-signalling models. -/
noncomputable def modelMax (sees : V → V → Prop) (A : Finset V) : ℝ :=
  sSup {r | ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧ r = meanSquare κ A}

lemma meanSquare_eq (κ : Kernel (V → Bool) (V → Bool)) (A : Finset V) :
    meanSquare κ A = ∫ w, (∑ i ∈ A, sgn i w) ^ 2 ∂winLaw κ := by
  rw [winLaw, integral_map measurable_wins.aemeasurable
    ((Finset.measurable_fun_sum A fun i _ => measurable_sgn i).pow_const 2).aestronglyMeasurable]
  rfl

lemma meanSquare_nonneg (κ : Kernel (V → Bool) (V → Bool)) (A : Finset V) : 0 ≤ meanSquare κ A :=
  integral_nonneg fun _ => sq_nonneg _

lemma abs_score_sum_le (A : Finset V) (w : V → Bool) : |∑ i ∈ A, sgn i w| ≤ A.card :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_sgn])

lemma meanSquare_le (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] (A : Finset V) :
    meanSquare κ A ≤ (A.card : ℝ) ^ 2 := by
  rw [meanSquare_eq]
  have h := integral_mono (integrable_sq_sum (P := winLaw κ) measurable_sgn abs_sgn A)
    (integrable_const ((A.card : ℝ) ^ 2)) fun w => by
      change (∑ i ∈ A, sgn i w) ^ 2 ≤ (A.card : ℝ) ^ 2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_score_sum_le A w) 2
  simpa using h

lemma modelMax_bddAbove (sees : V → V → Prop) (A : Finset V) :
    BddAbove {r | ∃ κ : Kernel (V → Bool) (V → Bool),
      IsMarkovKernel κ ∧ NoSig sees κ ∧ r = meanSquare κ A} :=
  ⟨(A.card : ℝ) ^ 2, by rintro r ⟨κ, _, -, rfl⟩; exact meanSquare_le κ A⟩

lemma meanSquare_le_modelMax {sees : V → V → Prop} (κ : Kernel (V → Bool) (V → Bool))
    [hm : IsMarkovKernel κ] (h : NoSig sees κ) (A : Finset V) : meanSquare κ A ≤ modelMax sees A :=
  le_csSup (modelMax_bddAbove sees A) ⟨κ, hm, h, rfl⟩

/-- Player `v` reads its result from the pattern of its block `b v`. -/
def readBlock (b : V → ℕ) (ω : ℕ → V → Bool) : V → Bool := fun v => ω (b v) v

lemma measurable_readBlock (b : V → ℕ) : Measurable (readBlock b) :=
  Measurable.of_eval fun v => (measurable_pi_apply v).comp (measurable_pi_apply (b v))

/-- **Gluing.** Independent sight-symmetric laws, read block by block, form a sight-symmetric law. -/
theorem join_sightSym {sees : V → V → Prop} (μ : ℕ → Measure (V → Bool))
    [∀ k, IsProbabilityMeasure (μ k)] (h : ∀ k, SightSym sees (μ k)) (b : V → ℕ) :
    SightSym sees ((Measure.infinitePi μ).map (readBlock b)) := by
  intro F i hiF hi
  have mr := measurable_restr F
  have mf := measurable_flip1 (V := V) i
  have mb := measurable_readBlock b
  let r : (ℕ → F → Bool) → F → Bool := fun c k => c (b k) k
  have mR : Measurable r :=
    Measurable.of_eval fun k => (measurable_pi_apply k).comp (measurable_pi_apply (b k))
  let φ : ℕ → (V → Bool) → F → Bool := fun k => if k = b i then F.restrict ∘ flip1 i else F.restrict
  have mφ (k : ℕ) : Measurable (φ k) := by
    by_cases hk : k = b i
    · simp only [φ, hk, ite_true]; exact mr.comp mf
    · simp only [φ, hk, ite_false]; exact mr
  have e1 : F.restrict ∘ flip1 i ∘ readBlock b = r ∘ fun ω k => φ k (ω k) := by
    funext ω k
    by_cases hk : k.1 = i
    · simp [Finset.restrict, flip1, readBlock, r, φ, hk]
    · by_cases hb : b k = b i
      · simp [Finset.restrict, flip1, readBlock, r, φ, hk, hb]
      · simp [Finset.restrict, flip1, readBlock, r, φ, hk, hb]
  have e2 : F.restrict ∘ readBlock b = r ∘ fun ω k => F.restrict (ω k) := rfl
  have m1 : Measurable fun (ω : ℕ → V → Bool) k => φ k (ω k) :=
    Measurable.of_eval fun k => (mφ k).comp (measurable_pi_apply k)
  have m2 : Measurable fun (ω : ℕ → V → Bool) k => F.restrict (ω k) :=
    Measurable.of_eval fun k => mr.comp (measurable_pi_apply k)
  rw [Measure.map_map mf mb, Measure.map_map mr (mf.comp mb), Measure.map_map mr mb, e1, e2,
    ← Measure.map_map mR m1, ← Measure.map_map mR m2, Measure.infinitePi_map_pi _ mφ,
    Measure.infinitePi_map_pi _ fun _ => mr]
  congr 2
  funext k
  by_cases hk : k = b i
  · simp only [φ, hk, ite_true]
    rw [← Measure.map_map mr mf]
    exact h _ F i hiF hi
  · simp only [φ, hk, ite_false]

/-- One model that is nearly as good, at infinitely many scales, as models chosen for each scale. -/
theorem one_model_for_all_scales {sees : V → V → Prop} (u : ℕ → V) (hu : Function.Injective u)
    {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 < modelMax sees ((Finset.range n).image u)) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧
      ∃ᶠ n : ℕ in atTop, c / 4 * (n : ℝ) ^ 2 ≤ meanSquare κ ((Finset.range n).image u) := by
  -- laws for arbitrarily large scales
  have pick (N : ℕ) : ∃ n, N < n ∧ ∃ μ : Measure (V → Bool), IsProbabilityMeasure μ ∧
      SightSym sees μ ∧ c * (n : ℝ) ^ 2 ≤ ∫ w, (∑ i ∈ (Finset.range n).image u, sgn i w) ^ 2 ∂μ := by
    obtain ⟨n, hn, h1⟩ := (h.and_eventually (eventually_gt_atTop N)).exists.imp fun _ => And.symm
    obtain ⟨κ₀, hm₀, h₀, -⟩ := exists_noSig sees
    obtain ⟨r, ⟨κ, _, hκ, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup (by exact ⟨_, κ₀, hm₀, h₀, rfl⟩) h1
    exact ⟨n, hn, winLaw κ, inferInstance, winLaw_sightSym κ hκ.flip, meanSquare_eq κ _ ▸ hr.le⟩
  choose next hnext law hprob hsym hlaw using pick
  obtain ⟨L, hL⟩ := exists_nat_gt (16 / c)
  -- the scales
  obtain ⟨N, Ns⟩ : ∃ N : ℕ → ℕ, ∀ k, N (k + 1) = next ((L + 1) * (N k + 1)) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℕ) 0 (fun _ m => next ((L + 1) * (m + 1))) k,
      fun _ => rfl⟩
  have Nlt (k : ℕ) : (L + 1) * (N k + 1) < N (k + 1) := Ns k ▸ hnext _
  have Nmono : StrictMono N := strictMono_nat_of_lt_succ fun k => by
    have := Nlt k; nlinarith [Nat.zero_le (L * (N k + 1))]
  let μ : ℕ → Measure (V → Bool) := fun k => law ((L + 1) * (N (k - 1) + 1))
  have (k : ℕ) : IsProbabilityMeasure (μ k) := hprob _
  -- the block of a player
  have ex (m : ℕ) : ∃ k, m < N k ∧ ∀ j < k, N j ≤ m := by
    have h1 : ∃ k, m < N k := ⟨m + 1, (Nat.lt_succ_self m).trans_le Nmono.le_apply⟩
    exact ⟨Nat.find h1, Nat.find_spec h1, fun j hj =>
      not_lt.1 fun hm => absurd (Nat.find_min' h1 hm) (not_le.2 hj)⟩
  choose idx hidx hidx' using ex
  let b : V → ℕ := fun v => if hv : ∃ m, u m = v then idx hv.choose else 0
  have hb (m : ℕ) : b (u m) = idx m := by
    have hv : ∃ m', u m' = u m := ⟨m, rfl⟩
    have : hv.choose = m := hu hv.choose_spec
    simp only [b, hv, dite_true, this]
  have hbk (k m : ℕ) (h1 : N k ≤ m) (h2 : m < N (k + 1)) : b (u m) = k + 1 := by
    rw [hb]
    refine le_antisymm (not_lt.1 fun hj => ?_) (not_lt.1 fun hj => ?_)
    · exact absurd (hidx' m _ hj) (not_le.2 h2)
    · exact absurd (hidx m) (not_lt.2 ((Nmono.monotone (Nat.lt_succ_iff.1 hj)).trans h1))
  have hs := join_sightSym (sees := sees) μ (fun k => hsym _) b
  have : IsProbabilityMeasure ((Measure.infinitePi μ).map (readBlock b)) :=
    ⟨by rw [Measure.map_apply (measurable_readBlock b) .univ]; simp⟩
  obtain ⟨κ, hm, hκ, hw⟩ := (win_laws_exactly sees _).2 hs
  refine ⟨κ, hm, hκ, ?_⟩
  rw [frequently_atTop]
  intro a
  refine ⟨N (a + 1), (Nat.le_succ a).trans Nmono.le_apply, ?_⟩
  set n := N (a + 1) with hn
  set A := (Finset.range n).image u
  have sumA (w : V → Bool) : ∑ i ∈ A, sgn i w = ∑ m ∈ Finset.range n, sgn (u m) w :=
    Finset.sum_image fun _ _ _ _ e => hu e
  have mS : Measurable fun w : V → Bool => ∑ i ∈ A, sgn i w :=
    Finset.measurable_fun_sum _ fun i _ => measurable_sgn i
  -- the glued pattern and the pattern of block `a+1` differ only at the first `N a` players
  have diff (ω : ℕ → V → Bool) :
      |∑ i ∈ A, sgn i (readBlock b ω) - ∑ i ∈ A, sgn i (ω (a + 1))| ≤ 2 * (N a : ℝ) := by
    have hNn : N a ≤ n := (Nmono (Nat.lt_succ_self a)).le
    rw [sumA, sumA, ← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _ hNn]
    have z : ∑ m ∈ Finset.Ico (N a) n, (sgn (u m) (readBlock b ω) - sgn (u m) (ω (a + 1))) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      simp [sgn, readBlock, hbk a m hm.1 hm.2]
    rw [z, add_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => (abs_sub _ _).trans
      (le_of_eq (by rw [abs_sgn, abs_sgn]))).trans ?_
    simp; linarith
  have i1 : Integrable (fun ω => (∑ i ∈ A, sgn i (readBlock b ω)) ^ 2) (Measure.infinitePi μ) :=
    integrable_sq_sum (s := fun i ω => sgn i (readBlock b ω))
      (fun i => (measurable_sgn i).comp (measurable_readBlock b)) (fun i ω => abs_sgn _ _) A
  have i2 : Integrable (fun ω => (∑ i ∈ A, sgn i (ω (a + 1))) ^ 2) (Measure.infinitePi μ) :=
    integrable_sq_sum (s := fun i (ω : ℕ → V → Bool) => sgn i (ω (a + 1)))
      (fun i => (measurable_sgn i).comp (measurable_pi_apply _)) (fun i ω => abs_sgn _ _) A
  have low : c * (n : ℝ) ^ 2 ≤ ∫ ω, (∑ i ∈ A, sgn i (ω (a + 1))) ^ 2 ∂Measure.infinitePi μ := by
    have h1 := hlaw ((L + 1) * (N a + 1))
    rw [← Ns] at h1
    have h2 : (Measure.infinitePi μ).map (fun ω => ω (a + 1)) = μ (a + 1) :=
      Measure.infinitePi_map_eval μ (a + 1)
    have h3 : ∫ w, (∑ i ∈ A, sgn i w) ^ 2 ∂μ (a + 1) =
        ∫ ω, (∑ i ∈ A, sgn i (ω (a + 1))) ^ 2 ∂Measure.infinitePi μ := by
      rw [← h2, integral_map (measurable_pi_apply _).aemeasurable (mS.pow_const 2).aestronglyMeasurable]
    rw [← h3]
    exact h1
  have cmp : ∫ ω, ((∑ i ∈ A, sgn i (ω (a + 1))) ^ 2 / 2 - (2 * (N a : ℝ)) ^ 2) ∂Measure.infinitePi μ ≤
      ∫ ω, (∑ i ∈ A, sgn i (readBlock b ω)) ^ 2 ∂Measure.infinitePi μ := by
    refine integral_mono ((i2.div_const 2).sub (integrable_const _)) i1 fun ω => ?_
    have d := diff ω
    have d2 : (∑ i ∈ A, sgn i (readBlock b ω) - ∑ i ∈ A, sgn i (ω (a + 1))) ^ 2 ≤
        (2 * (N a : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) d 2
    change (∑ i ∈ A, sgn i (ω (a + 1))) ^ 2 / 2 - (2 * (N a : ℝ)) ^ 2 ≤
      (∑ i ∈ A, sgn i (readBlock b ω)) ^ 2
    nlinarith [sq_nonneg (2 * ∑ i ∈ A, sgn i (readBlock b ω) - ∑ i ∈ A, sgn i (ω (a + 1)))]
  rw [integral_sub (i2.div_const 2) (integrable_const _), integral_div, integral_const] at cmp
  simp only [probReal_univ, one_smul] at cmp
  have e : meanSquare κ A = ∫ ω, (∑ i ∈ A, sgn i (readBlock b ω)) ^ 2 ∂Measure.infinitePi μ := by
    rw [meanSquare_eq, hw, integral_map (measurable_readBlock b).aemeasurable
      (mS.pow_const 2).aestronglyMeasurable]
  rw [e]
  -- the first `N a` players are negligible at scale `n`
  have small : 16 * (N a : ℝ) ^ 2 ≤ c * (n : ℝ) ^ 2 := by
    have h1 : ((L : ℝ) + 1) * (N a + 1) < n := by exact_mod_cast Nlt a
    have h2 : 16 ≤ c * ((L : ℝ) + 1) := by
      have := (div_lt_iff₀ hc).1 hL; nlinarith
    have h3 : (0 : ℝ) ≤ N a := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h5 : ((L : ℝ) + 1) * N a ≤ n := by nlinarith
    have h6 : (((L : ℝ) + 1) * N a) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    calc 16 * (N a : ℝ) ^ 2 ≤ c * ((L : ℝ) + 1) * (N a : ℝ) ^ 2 := by gcongr
      _ ≤ c * ((L : ℝ) + 1) * (N a : ℝ) ^ 2 * (L + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ = c * (((L : ℝ) + 1) * N a) ^ 2 := by ring
      _ ≤ c * (n : ℝ) ^ 2 := by gcongr
  nlinarith

/-- **Model by model equals uniform.** Along a sequence of distinct players, `E (score sum)^2 / n^2`
tends to `0` for every measurable no-signalling model iff its supremum over all of them does. -/
theorem each_model_iff_uniform {sees : V → V → Prop} (u : ℕ → V) (hu : Function.Injective u) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      Tendsto (fun n : ℕ => meanSquare κ ((Finset.range n).image u) / (n : ℝ) ^ 2) atTop (𝓝 0)) ↔
      Tendsto (fun n : ℕ => modelMax sees ((Finset.range n).image u) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h0 (A : Finset V) : 0 ≤ modelMax sees A := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨κ, _, -, rfl⟩
    exact meanSquare_nonneg κ A
  constructor
  · intro h
    by_contra hc
    have : ∃ c > 0, ∃ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ 2 < modelMax sees ((Finset.range n).image u) := by
      by_contra hn
      push Not at hn
      refine hc (Metric.tendsto_atTop'.2 fun ε hε => ?_)
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hn (ε / 2) (half_pos hε))
      refine ⟨M, fun n hnM => ?_⟩
      have h1 := hM n hnM.le
      have hn0 : 0 < n := by omega
      have hp : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (h0 _) hp.le), div_lt_iff₀ hp]
      nlinarith
    obtain ⟨c, hc0, hf⟩ := this
    obtain ⟨κ, hm, hκ, hfr⟩ := one_model_for_all_scales u hu hc0 hf
    have h1 := (h κ hm hκ).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 4))
    obtain ⟨n, hn, h2, h3⟩ := (hfr.and_eventually (h1.and (eventually_gt_atTop 0))).exists
    rw [div_lt_iff₀ (by positivity)] at h2
    linarith
  · intro h κ hm hκ
    exact squeeze_zero (fun n => div_nonneg (meanSquare_nonneg κ _) (sq_nonneg _))
      (fun n => div_le_div_of_nonneg_right (meanSquare_le_modelMax κ hκ _) (sq_nonneg _)) h

end R3.H3

#print axioms R3.H3.join_sightSym
#print axioms R3.H3.one_model_for_all_scales
#print axioms R3.H3.each_model_iff_uniform
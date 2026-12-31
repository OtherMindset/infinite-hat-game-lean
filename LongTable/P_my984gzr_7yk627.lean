import LongTable.P_my97wjp6_f3xw44
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Bounded mutual cliques force the one-half limit along every sequence of players

Two players are mutual when each sees the other's hat. If no finite set of pairwise mutual players
has more than `k` members, then in every measurable no-signalling model the share of winners tends
to `1/2` almost surely, along every sequence of distinct players. No acyclicity is needed.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R3.H3

variable {V : Type*}

/-- A finite set of players who pairwise see each other. -/
def MutualClique (sees : V → V → Prop) (C : Finset V) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → sees i j ∧ sees j i

/-! ## A mean-square bound for families that are orthogonal off a graph -/

section Bound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_sq_sum {s : V → Ω → ℝ} (hm : ∀ i, Measurable (s i)) (h1 : ∀ i ω, |s i ω| = 1)
    (A : Finset V) : Integrable (fun ω => (∑ i ∈ A, s i ω) ^ 2) P := by
  refine Integrable.of_bound (C := (A.card : ℝ) ^ 2)
    ((Finset.measurable_fun_sum A fun i _ => hm i).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [h1]

lemma integrable_mul_sign {s : V → Ω → ℝ} (hm : ∀ i, Measurable (s i)) (h1 : ∀ i ω, |s i ω| = 1)
    (i j : V) : Integrable (fun ω => s i ω * s j ω) P :=
  Integrable.of_bound (C := 1) ((hm i).mul (hm j)).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_mul, h1, h1]; norm_num)

/-- The first absolute moment is at most the root of the second moment. -/
lemma integral_abs_le_sqrt {X : Ω → ℝ} (hX : Measurable X) (h2 : Integrable (fun ω => X ω ^ 2) P) :
    ∫ ω, |X ω| ∂P ≤ √(∫ ω, X ω ^ 2 ∂P) := by
  have hL : MemLp X 2 P := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 h2
  have hi : Integrable (fun ω => |X ω|) P := (hL.integrable one_le_two).abs
  refine Real.le_sqrt_of_sq_le ?_
  set a := ∫ ω, |X ω| ∂P
  have h0 : 0 ≤ ∫ ω, (|X ω| - a) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have e : ∫ ω, (|X ω| - a) ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P - 2 * a * a + a ^ 2 := by
    have : (fun ω => (|X ω| - a) ^ 2) = fun ω => X ω ^ 2 - 2 * a * |X ω| + a ^ 2 := by
      funext ω; rw [sub_sq, sq_abs]; ring
    have h3 : Integrable (fun ω => X ω ^ 2 - 2 * a * |X ω|) P := h2.sub (hi.const_mul _)
    rw [this, integral_add h3 (integrable_const _),
      integral_sub h2 (hi.const_mul _), integral_const_mul, integral_const]
    simp [a]
  nlinarith

/-- **Mean-square bound.** Signs that are orthogonal for non-mutual pairs: on a finite set `A`
without mutual cliques of more than `k` members, `E (∑ s_i)^2 ≤ 4 |A|^(2 - 2/2^k)`. -/
theorem sq_sum_le {sees : V → V → Prop} {s : V → Ω → ℝ} (hm : ∀ i, Measurable (s i))
    (h1 : ∀ i ω, |s i ω| = 1)
    (h0 : ∀ i j, i ≠ j → ¬ (sees i j ∧ sees j i) → ∫ ω, s i ω * s j ω ∂P = 0) (k : ℕ) :
    ∀ A : Finset V, (∀ C ⊆ A, MutualClique sees C → C.card ≤ k) →
      ∫ ω, (∑ i ∈ A, s i ω) ^ 2 ∂P ≤ 4 * (A.card : ℝ) ^ (2 - 2 / 2 ^ k : ℝ) := by
  induction k with
  | zero =>
    intro A hA
    have : A = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have := hA {i} (by simpa using hi) (by intro a ha b hb hab; simp_all)
      simp at this
    subst this; simp
  | succ k ih =>
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty, Finset.card_empty]
      have : (0 : ℝ) ≤ 4 * ((0 : ℕ) : ℝ) ^ (2 - 2 / 2 ^ (k + 1) : ℝ) := by positivity
      simpa using this
    let N : V → Finset V := fun i => {j ∈ A | i ≠ j ∧ sees i j ∧ sees j i}
    set n : ℝ := (A.card : ℝ) with hn
    have hn1 : 1 ≤ n := Nat.one_le_cast.2 (Finset.card_pos.2 hne)
    have hr : (0 : ℝ) ≤ 2 - 2 / 2 ^ k := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have : 2 / 2 ^ k ≤ (2 : ℝ) := div_le_self (by norm_num) this
      linarith
    have hN (i : V) (hi : i ∈ A) : ∫ ω, (∑ j ∈ N i, s j ω) ^ 2 ∂P ≤ 4 * n ^ (2 - 2 / 2 ^ k : ℝ) := by
      refine (ih (N i) fun C hC hcl => ?_).trans ?_
      · have hiC : i ∉ C := fun h => (Finset.mem_filter.1 (hC h)).2.1 rfl
        have := hA (insert i C) (Finset.insert_subset hi fun j hj =>
          (Finset.mem_filter.1 (hC hj)).1) (by
            intro a ha b hb hab
            rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
            · exact absurd (ha.trans hb.symm) hab
            · exact ha ▸ (Finset.mem_filter.1 (hC hb)).2.2
            · exact hb ▸ (Finset.mem_filter.1 (hC ha)).2.2.symm
            · exact hcl a ha b hb hab)
        rw [Finset.card_insert_of_notMem hiC] at this
        omega
      · have hc : ((N i).card : ℝ) ≤ n := Nat.cast_le.2 (Finset.card_filter_le _ _)
        gcongr
    have key (i : V) (hi : i ∈ A) : ∑ j ∈ A, ∫ ω, s i ω * s j ω ∂P ≤
        1 + 2 * n ^ (1 - 1 / 2 ^ k : ℝ) := by
      have split : ∑ j ∈ A, ∫ ω, s i ω * s j ω ∂P =
          1 + ∫ ω, s i ω * ∑ j ∈ N i, s j ω ∂P := by
        rw [← Finset.add_sum_erase A _ hi]
        congr 1
        · have : (fun ω => s i ω * s i ω) = fun _ => (1 : ℝ) := by
            funext ω; rw [← abs_mul_abs_self, h1]; norm_num
          rw [this]; simp
        · simp_rw [Finset.mul_sum]
          rw [integral_finsetSum _ fun j _ => integrable_mul_sign hm h1 i j]
          symm
          refine Finset.sum_subset (fun j hj => ?_) fun j hj hj' => ?_
          · obtain ⟨a, b, -⟩ := Finset.mem_filter.1 hj
            exact Finset.mem_erase.2 ⟨b.symm, a⟩
          · obtain ⟨a, b⟩ := Finset.mem_erase.1 hj
            exact h0 i j a.symm fun h => hj' (Finset.mem_filter.2 ⟨b, a.symm, h⟩)
      rw [split]
      have mS : Measurable fun ω => ∑ j ∈ N i, s j ω := Finset.measurable_fun_sum _ fun j _ => hm j
      have iS := integrable_sq_sum (P := P) hm h1 (N i)
      have iS1 : Integrable (fun ω => |∑ j ∈ N i, s j ω|) P :=
        (((memLp_two_iff_integrable_sq mS.aestronglyMeasurable).2 iS).integrable one_le_two).abs
      have b1 : ∫ ω, s i ω * ∑ j ∈ N i, s j ω ∂P ≤ ∫ ω, |∑ j ∈ N i, s j ω| ∂P := by
        refine integral_mono ?_ iS1 fun ω => ?_
        · exact iS1.mono' ((hm i).mul mS).aestronglyMeasurable
            (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_mul, h1, one_mul])
        · calc s i ω * ∑ j ∈ N i, s j ω ≤ |s i ω * ∑ j ∈ N i, s j ω| := le_abs_self _
            _ = _ := by rw [abs_mul, h1, one_mul]
      have b2 := integral_abs_le_sqrt mS iS
      have b3 : √(∫ ω, (∑ j ∈ N i, s j ω) ^ 2 ∂P) ≤ 2 * n ^ (1 - 1 / 2 ^ k : ℝ) := by
        refine (Real.sqrt_le_sqrt (hN i hi)).trans (le_of_eq ?_)
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
        have : n ^ (1 - 1 / 2 ^ k : ℝ) * n ^ (1 - 1 / 2 ^ k : ℝ) = n ^ (2 - 2 / 2 ^ k : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
        rw [← this]; ring
      linarith
    have total : ∫ ω, (∑ i ∈ A, s i ω) ^ 2 ∂P = ∑ i ∈ A, ∑ j ∈ A, ∫ ω, s i ω * s j ω ∂P := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_mul_sign hm h1 i j]
      exact Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun j _ => integrable_mul_sign hm h1 i j
    rw [total]
    refine (Finset.sum_le_sum key).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← hn]
    have e1 : n * n ^ (1 - 1 / 2 ^ k : ℝ) = n ^ (2 - 2 / 2 ^ (k + 1) : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one n]
      rw [← Real.rpow_add (by linarith)]
      congr 1
      rw [pow_succ]; field_simp; ring
    have e2 : n ≤ n ^ (2 - 2 / 2 ^ (k + 1) : ℝ) := by
      rw [← e1]
      refine le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hn1 ?_)
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have : 1 / 2 ^ k ≤ (1 : ℝ) := div_le_self (by norm_num) this
      linarith
    calc n * (1 + 2 * n ^ (1 - 1 / 2 ^ k : ℝ)) = n + 2 * (n * n ^ (1 - 1 / 2 ^ k : ℝ)) := by ring
      _ ≤ _ := by rw [e1]; linarith

end Bound

/-! ## From the mean-square bound to almost sure convergence -/

/-- A sequence with steps at most one whose averages vanish along `(j+1)^M` has vanishing averages. -/
lemma average_of_powers {S : ℕ → ℝ} (hS : ∀ n, |S (n + 1) - S n| ≤ 1) (M : ℕ) (hM : 0 < M)
    (h : Tendsto (fun j : ℕ => S ((j + 1) ^ M) / ((j + 1 : ℕ) ^ M : ℕ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => S n / n) atTop (𝓝 0) := by
  have mono : Monotone fun n : ℕ => S n + n := monotone_nat_of_le_succ fun n => by
    have := (abs_le.1 (hS n)).1; push_cast; linarith
  have hc : Tendsto (fun j : ℕ => (j + 1) ^ M) atTop atTop :=
    (tendsto_pow_atTop hM.ne').comp (tendsto_add_atTop_nat 1)
  have key : Tendsto (fun n : ℕ => (S n + n) / n) atTop (𝓝 1) := by
    refine tendsto_div_of_monotone_of_exists_subseq_tendsto_div (fun n : ℕ => S n + n) 1 mono
      fun a ha => ⟨fun j => (j + 1) ^ M, ?_, hc, ?_⟩
    · have h1 : Tendsto (fun j : ℕ => (((j : ℝ) + 1 + 1) / (j + 1)) ^ M) atTop (𝓝 (1 ^ M)) := by
        refine Tendsto.pow ?_ M
        have h2 : Tendsto (fun j : ℕ => 1 + 1 / ((j : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h2
        refine h2.congr fun j => ?_
        have : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [one_pow] at h1
      filter_upwards [h1.eventually (gt_mem_nhds ha)] with j hj
      rw [div_pow, div_lt_iff₀ (by positivity)] at hj
      push_cast
      exact hj.le
    · have h3 := h.add_const 1
      rw [zero_add] at h3
      refine h3.congr fun j => ?_
      have : (((j + 1 : ℕ) ^ M : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
  have h4 := key.sub_const 1
  rw [sub_self] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The score of player `i` in a win pattern: `1` for a win, `-1` for a loss. -/
noncomputable def sgn (i : V) (w : V → Bool) : ℝ := if w i then 1 else -1

lemma measurable_sgn (i : V) : Measurable (sgn i) :=
  (measurable_of_countable fun b : Bool => if b then (1 : ℝ) else -1).comp (measurable_pi_apply i)

lemma abs_sgn (i : V) (w : V → Bool) : |sgn i w| = 1 := by unfold sgn; split_ifs <;> simp

lemma sgn_flip1 (i j : V) (w : V → Bool) : sgn j (flip1 i w) = if j = i then -sgn j w else sgn j w := by
  by_cases h : j = i
  · subst h; cases hw : w j <;> simp [sgn, flip1, hw]
  · simp [sgn, flip1, h]

/-- Players who do not both see each other have uncorrelated results. -/
lemma sgn_orthogonal {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) {μ : Measure (V → Bool)}
    (h : SightSym sees μ) {i j : V} (hij : i ≠ j) (hn : ¬ (sees i j ∧ sees j i)) :
    ∫ w, sgn i w * sgn j w ∂μ = 0 := by
  wlog hji : ¬ sees j i generalizing i j
  · have := this hij.symm (fun h => hn h.symm) (fun h' => hn ⟨h', not_not.1 hji⟩)
    simpa [mul_comm] using this
  let F : Finset V := {i, j}
  let g : (F → Bool) → ℝ := fun c => (if c ⟨i, by simp [F]⟩ then 1 else -1) *
    if c ⟨j, by simp [F]⟩ then 1 else -1
  have mg : Measurable g := measurable_of_countable _
  have hg (w : V → Bool) : g (F.restrict w) = sgn i w * sgn j w := rfl
  have e := h F i (by simp [F]) (by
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
theorem score_average_tendsto {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (k : ℕ)
    (hk : ∀ C : Finset V, MutualClique sees C → C.card ≤ k) (μ : Measure (V → Bool))
    [IsProbabilityMeasure μ] (h : SightSym sees μ) (u : ℕ → V) (hu : Function.Injective u) :
    ∀ᵐ w ∂μ, Tendsto (fun n : ℕ => (∑ m ∈ Finset.range n, sgn (u m) w) / n) atTop (𝓝 0) := by
  set S : ℕ → (V → Bool) → ℝ := fun n w => ∑ m ∈ Finset.range n, sgn (u m) w with hS
  have bound (n : ℕ) : ∫ w, S n w ^ 2 ∂μ ≤ 4 * (n : ℝ) ^ (2 - 2 / 2 ^ k : ℝ) := by
    have := sq_sum_le (P := μ) (sees := sees) (s := sgn) measurable_sgn abs_sgn
      (fun i j hij hn => sgn_orthogonal hirr h hij hn) k ((Finset.range n).image u)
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

/-- The number of winners among the first `n` players of the sequence `u`. -/
noncomputable def winCount (u : ℕ → V) (n : ℕ) (p : (V → Bool) × (V → Bool)) : ℕ :=
  {m ∈ Finset.range n | p.2 (u m) = p.1 (u m)}.card

lemma share_of_score {u : ℕ → V} {p : (V → Bool) × (V → Bool)}
    (h : Tendsto (fun n : ℕ => (∑ m ∈ Finset.range n, sgn (u m) (wins p)) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have h2 := (h.div_const 2).add_const (1 / 2 : ℝ)
  rw [zero_div, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have : ∑ m ∈ Finset.range n, sgn (u m) (wins p) = 2 * (winCount u n p : ℝ) - n := by
    have e (m : ℕ) : sgn (u m) (wins p) = 2 * (if p.2 (u m) = p.1 (u m) then 1 else 0) - 1 := by
      by_cases hp : p.2 (u m) = p.1 (u m) <;> simp [sgn, wins, hp]; norm_num
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [winCount]
  rw [this]
  field_simp
  ring

/-- **The one-half limit for bounded mutual cliques.** -/
theorem share_tendsto_half {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (k : ℕ)
    (hk : ∀ C : Finset V, MutualClique sees C → C.card ≤ k) (κ : Kernel (V → Bool) (V → Bool))
    [IsMarkovKernel κ] (h : FlipNoSig sees κ) (u : ℕ → V) (hu : Function.Injective u) :
    ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have := score_average_tendsto hirr k hk (winLaw κ) (winLaw_sightSym κ h) u hu
  filter_upwards [ae_of_ae_map measurable_wins.aemeasurable this] with p hp
  exact share_of_score hp

end R3.H3

#print axioms R3.H3.sq_sum_le
#print axioms R3.H3.score_average_tendsto
#print axioms R3.H3.share_tendsto_half
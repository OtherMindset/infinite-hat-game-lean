import LongTable.P_my984gzr_7yk627
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exponential tail bound for the number of winners

Players carry labels `b : V → ι`. Assume that every nonempty finite set of players with pairwise
distinct labels has a member seen by nobody in the set (`CycleBreaking`). Then for every measurable
no-signalling model and every finite set `A` of players, the sum of the scores (`+1` for a win, `-1`
for a loss) over `A` is sub-Gaussian with variance proxy `∑ k, |{i ∈ A : b i = k}|^2`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
open R3.H3

namespace R4.H4.Tail

variable {V ι : Type*}

/-- Every nonempty finite set of players with pairwise distinct labels has a member that no member
of the set sees. -/
def CycleBreaking (sees : V → V → Prop) (b : V → ι) : Prop :=
  ∀ F : Finset V, F.Nonempty → Set.InjOn b F → ∃ i ∈ F, Unseen sees F i

/-- The product of the scores over `F` has mean zero when some member of `F` is unseen by `F`. -/
theorem integral_prod_sgn {sees : V → V → Prop} {μ : Measure (V → Bool)} (h : SightSym sees μ)
    {F : Finset V} {i : V} (hiF : i ∈ F) (hi : Unseen sees F i) :
    ∫ w, ∏ j ∈ F, sgn j w ∂μ = 0 := by
  let g : (F → Bool) → ℝ := fun c => ∏ j : F, if c j then 1 else -1
  have mg : Measurable g := measurable_of_countable _
  have mr := measurable_restr F
  have mf := measurable_flip1 (V := V) i
  have e (w : V → Bool) : ∏ j ∈ F, sgn j w = g (F.restrict w) := by
    rw [← Finset.prod_coe_sort F]; rfl
  have fl (w : V → Bool) : ∏ j ∈ F, sgn j (flip1 i w) = -∏ j ∈ F, sgn j w := by
    rw [← Finset.mul_prod_erase F _ hiF, ← Finset.mul_prod_erase F _ hiF, sgn_flip1, ite_eq_left rfl,
      neg_mul]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by
      rw [sgn_flip1, ite_eq_right (Finset.ne_of_mem_erase hj)]
  have h1 : ∫ w, ∏ j ∈ F, sgn j w ∂μ = ∫ w, ∏ j ∈ F, sgn j (flip1 i w) ∂μ := by
    simp_rw [e]
    rw [← integral_map mr.aemeasurable mg.aestronglyMeasurable, ← h F i hiF hi,
      integral_map mr.aemeasurable mg.aestronglyMeasurable,
      integral_map (f := fun w => g (F.restrict w)) mf.aemeasurable (mg.comp mr).aestronglyMeasurable]
  simp_rw [fl, integral_neg] at h1
  linarith

/-- The sum of the scores of the players of `A` with label `k`. -/
noncomputable def part (A : Finset V) (b : V → ι) (k : ι) (w : V → Bool) : ℝ :=
  ∑ i ∈ A with b i = k, sgn i w

lemma integral_prod_part {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b)
    {μ : Measure (V → Bool)} [IsProbabilityMeasure μ] (h : SightSym sees μ) (A : Finset V)
    (c d : ι → ℝ) (K : Finset ι) : ∀ G : Finset V, Set.InjOn b G → (∀ j ∈ G, b j ∉ K) →
      Integrable (fun w => (∏ j ∈ G, sgn j w) * ∏ k ∈ K, (c k + d k * part A b k w)) μ ∧
      ∫ w, (∏ j ∈ G, sgn j w) * ∏ k ∈ K, (c k + d k * part A b k w) ∂μ =
        if G = ∅ then ∏ k ∈ K, c k else 0 := by
  induction K using Finset.induction_on with
  | empty =>
    intro G hG _
    have mG : Measurable fun w : V → Bool => ∏ j ∈ G, sgn j w :=
      Finset.measurable_fun_prod _ fun j _ => measurable_sgn j
    refine ⟨?_, ?_⟩
    · simp only [Finset.prod_empty, mul_one]
      exact Integrable.of_bound (C := 1) mG.aestronglyMeasurable (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, Finset.abs_prod]; simp [abs_sgn])
    · simp only [Finset.prod_empty, mul_one]
      by_cases hG0 : G = ∅
      · simp [hG0]
      · obtain ⟨i, hiG, hi⟩ := hb G (Finset.nonempty_iff_ne_empty.2 hG0) hG
        rw [ite_eq_right hG0, integral_prod_sgn h hiG hi]
  | insert k K hk ih =>
    intro G hG hGK
    have hGK' : ∀ j ∈ G, b j ∉ K := fun j hj hm => hGK j hj (Finset.mem_insert_of_mem hm)
    have hG' (i : V) (hi : i ∈ A.filter fun i => b i = k) :
        i ∉ G ∧ Set.InjOn b (insert i G : Finset V) ∧ ∀ j ∈ insert i G, b j ∉ K := by
      have hik : b i = k := (Finset.mem_filter.1 hi).2
      have hne : ∀ j ∈ G, b j ≠ k := fun j hj e => hGK j hj (e ▸ Finset.mem_insert_self _ _)
      have hiG : i ∉ G := fun hm => hne i hm hik
      refine ⟨hiG, ?_, fun j hj => ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hiG)]
        refine ⟨hG, ?_⟩
        rintro ⟨j, hj, e⟩
        exact hne j hj (e.trans hik)
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [hik]; exact hk
        · exact hGK' j hj
    have e (w : V → Bool) : (∏ j ∈ G, sgn j w) * ∏ l ∈ insert k K, (c l + d l * part A b l w) =
        c k * ((∏ j ∈ G, sgn j w) * ∏ l ∈ K, (c l + d l * part A b l w)) +
        d k * ∑ i ∈ A with b i = k,
          (∏ j ∈ insert i G, sgn j w) * ∏ l ∈ K, (c l + d l * part A b l w) := by
      have : ∑ i ∈ A with b i = k,
          (∏ j ∈ insert i G, sgn j w) * ∏ l ∈ K, (c l + d l * part A b l w) =
          part A b k w * ((∏ j ∈ G, sgn j w) * ∏ l ∈ K, (c l + d l * part A b l w)) := by
        rw [part, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by
          rw [Finset.prod_insert (hG' i hi).1, mul_assoc]
      rw [this, Finset.prod_insert hk]
      ring
    have i1 := (ih G hG hGK').1.const_mul (c k)
    have i2 := (integrable_finsetSum _ fun i hi =>
      (ih (insert i G) (hG' i hi).2.1 (hG' i hi).2.2).1).const_mul (d k)
    refine ⟨?_, ?_⟩
    · simp_rw [e]; exact i1.add i2
    · simp_rw [e]
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_finsetSum _ fun i hi =>
        (ih (insert i G) (hG' i hi).2.1 (hG' i hi).2.2).1, (ih G hG hGK').2,
        Finset.sum_eq_zero fun i hi => by
          rw [(ih (insert i G) (hG' i hi).2.1 (hG' i hi).2.2).2, ite_eq_right (Finset.insert_ne_empty _ _)]]
      split_ifs
      · rw [Finset.prod_insert hk]; ring
      · ring

lemma exp_le_chord {T n : ℝ} (hn : 0 < n) (hT : |T| ≤ n) (t : ℝ) :
    Real.exp (t * T) ≤ Real.cosh (t * n) + Real.sinh (t * n) / n * T := by
  obtain ⟨h1, h2⟩ := abs_le.1 hT
  have p1 : 0 ≤ (1 + T / n) / 2 := by
    have : -1 ≤ T / n := by rw [le_div_iff₀ hn]; linarith
    linarith
  have p2 : 0 ≤ (1 - T / n) / 2 := by
    have : T / n ≤ 1 := by rw [div_le_iff₀ hn]; linarith
    linarith
  have c := convexOn_exp.2 (Set.mem_univ (t * n)) (Set.mem_univ (-(t * n))) p1 p2 (by ring)
  simp only [smul_eq_mul] at c
  have e : (1 + T / n) / 2 * (t * n) + (1 - T / n) / 2 * -(t * n) = t * T := by field_simp; ring
  rw [e] at c
  refine c.trans (le_of_eq ?_)
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- `∑ k, |{i ∈ A : b i = k}|^2`. -/
noncomputable def sqSizes (A : Finset V) (b : V → ι) : ℕ :=
  ∑ k ∈ A.image b, ({i ∈ A | b i = k}.card) ^ 2

lemma abs_part_le (A : Finset V) (b : V → ι) (k : ι) (w : V → Bool) :
    |part A b k w| ≤ {i ∈ A | b i = k}.card :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_sgn])

lemma sum_part (A : Finset V) (b : V → ι) (w : V → Bool) :
    ∑ k ∈ A.image b, part A b k w = ∑ i ∈ A, sgn i w :=
  Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem b hi) _

/-- **Product bound for the exponential moments.** -/
theorem exp_moment_le {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b)
    {μ : Measure (V → Bool)} [IsProbabilityMeasure μ] (h : SightSym sees μ) (A : Finset V) (t : ℝ) :
    ∫ w, Real.exp (t * ∑ i ∈ A, sgn i w) ∂μ ≤
      ∏ k ∈ A.image b, Real.cosh (t * {i ∈ A | b i = k}.card) := by
  obtain ⟨i1, e1⟩ := integral_prod_part hb h A
    (fun k => Real.cosh (t * {i ∈ A | b i = k}.card))
    (fun k => Real.sinh (t * {i ∈ A | b i = k}.card) / {i ∈ A | b i = k}.card)
    (A.image b) ∅ (by simp) (by simp)
  simp only [Finset.prod_empty, one_mul, ite_true] at i1 e1
  rw [← e1]
  refine integral_mono_of_nonneg (ae_of_all _ fun w => (Real.exp_pos _).le) i1 (ae_of_all _ fun w => ?_)
  change Real.exp (t * ∑ i ∈ A, sgn i w) ≤ _
  rw [← sum_part A b w, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k hk => ?_
  obtain ⟨i, hi, hik⟩ := Finset.mem_image.1 hk
  have : 0 < {i ∈ A | b i = k}.card := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hik⟩⟩
  exact exp_le_chord (by exact_mod_cast this) (abs_part_le A b k w) t

theorem subgaussian {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b)
    {μ : Measure (V → Bool)} [IsProbabilityMeasure μ] (h : SightSym sees μ) (A : Finset V) :
    HasSubgaussianMGF (fun w => ∑ i ∈ A, sgn i w) (sqSizes A b : ℝ≥0) μ := by
  have mS : Measurable fun w : V → Bool => ∑ i ∈ A, sgn i w :=
    Finset.measurable_fun_sum _ fun i _ => measurable_sgn i
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine Integrable.of_bound (C := Real.exp (|t| * A.card))
      (mS.const_mul t).exp.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    simp [abs_sgn]
  · refine (exp_moment_le hb h A t).trans ?_
    refine (Finset.prod_le_prod₀ (fun k _ => (Real.cosh_pos _).le)
      fun k _ => Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
    rw [← Real.exp_sum]
    congr 1
    simp only [sqSizes]
    push_cast
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **Tail bound**, for every sight-symmetric law on win patterns. -/
theorem tail_le {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b)
    {μ : Measure (V → Bool)} [IsProbabilityMeasure μ] (h : SightSym sees μ) (A : Finset V)
    {x : ℝ} (hx : 0 ≤ x) :
    μ.real {w | x ≤ |∑ i ∈ A, sgn i w|} ≤ 2 * Real.exp (-x ^ 2 / (2 * sqSizes A b)) := by
  have s := subgaussian hb h A
  have h1 := s.measure_ge_le hx
  have h2 := s.neg.measure_ge_le hx
  have u : {w : V → Bool | x ≤ |∑ i ∈ A, sgn i w|} ⊆
      {w | x ≤ ∑ i ∈ A, sgn i w} ∪ {w | x ≤ (-fun w => ∑ i ∈ A, sgn i w) w} := fun w hw => by
    have hw' : x ≤ |∑ i ∈ A, sgn i w| := by simpa using hw
    rcases le_abs.1 hw' with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine (measureReal_mono u).trans ((measureReal_union_le _ _).trans ?_)
  simp only [NNReal.coe_natCast] at h1 h2
  linarith

/-- **Tail bound for models.** For every measurable no-signalling model, the number of winners in
`A` differs from `|A|/2` by at least `x/2` with probability at most
`2 exp (-x^2 / (2 ∑ k |A_k|^2))`. -/
theorem model_tail_le {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b)
    (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] (h : NoSig sees κ) (A : Finset V)
    {x : ℝ} (hx : 0 ≤ x) :
    (play κ).real {p | x ≤ |2 * ({i ∈ A | p.2 i = p.1 i}.card : ℝ) - A.card|} ≤
      2 * Real.exp (-x ^ 2 / (2 * sqSizes A b)) := by
  have := tail_le hb (winLaw_sightSym κ h.flip) A hx
  have ms : MeasurableSet {w : V → Bool | x ≤ |∑ i ∈ A, sgn i w|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_fun_sum _ fun i _ => measurable_sgn i))
  rw [winLaw, map_measureReal_apply measurable_wins ms] at this
  convert this using 2
  ext p
  have e : ∑ i ∈ A, sgn i (wins p) = 2 * ({i ∈ A | p.2 i = p.1 i}.card : ℝ) - A.card := by
    have e1 (i : V) : sgn i (wins p) = 2 * (if p.2 i = p.1 i then 1 else 0) - 1 := by
      by_cases hp : p.2 i = p.1 i <;> simp [sgn, wins, hp]; norm_num
    simp_rw [e1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, e]

/-- With no directed cycle of sight the identity labels are cycle breaking: the bound is Hoeffding's. -/
theorem cycleBreaking_id {sees : V → V → Prop} (h : Acyclic sees) : CycleBreaking sees (id : V → V) :=
  fun F hF _ => (acyclic_iff_hasUnseen sees).1 h F hF

/-- Non-vacuity beyond the acyclic case: when players see exactly the others of their own block, the
block labels are cycle breaking. -/
theorem cycleBreaking_blocks (b : V → ι) :
    CycleBreaking (fun j i => j ≠ i ∧ b j = b i) b := fun _ ⟨i, hi⟩ hF =>
  ⟨i, hi, fun _ hj h => h.1 (hF hj hi h.2)⟩

end R4.H4.Tail

#print axioms R4.H4.Tail.exp_moment_le
#print axioms R4.H4.Tail.tail_le
#print axioms R4.H4.Tail.model_tail_le
#print axioms R4.H4.Tail.cycleBreaking_id
#print axioms R4.H4.Tail.cycleBreaking_blocks
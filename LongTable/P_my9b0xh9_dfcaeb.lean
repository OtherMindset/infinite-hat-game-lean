import LongTable.P_my995ii0_0tbb6k

/-!
The one-half limit for bounded mutual cliques when only the two-player marginals of the model are
almost-everywhere measurable in the hats.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R4.H4L.PairWeak

open R3.H3

variable {V : Type*}

/-- The joint guess law of any two players (or one) is almost-everywhere measurable in the hats. -/
def PairMeas (law : (V → Bool) → Measure (V → Bool)) : Prop :=
  ∀ F : Finset V, F.card ≤ 2 → AEMeasurable (fun x => (law x).map F.restrict) (hats V)

/-- Pair no-signalling, in the almost-everywhere form. -/
def PairNoSig (sees : V → V → Prop) (law : (V → Bool) → Measure (V → Bool)) : Prop :=
  ∀ (F : Finset V), F.card ≤ 2 → ∀ i ∈ F, Unseen sees F i →
    ∀ᵐ x ∂hats V, (law (flip1 i x)).map F.restrict = (law x).map F.restrict

/-- **Mean-square bound for a correlation matrix.** -/
lemma corr_bound {sees : V → V → Prop} {c : V → V → ℝ} (hd : ∀ i, c i i = 1)
    (h0 : ∀ i j, i ≠ j → ¬ (sees i j ∧ sees j i) → c i j = 0)
    (hcs : ∀ i (B : Finset V), (∑ j ∈ B, c i j) ^ 2 ≤ ∑ j ∈ B, ∑ k ∈ B, c j k) (k : ℕ) :
    ∀ A : Finset V, (∀ C ⊆ A, MutualClique sees C → C.card ≤ k) →
      ∑ i ∈ A, ∑ j ∈ A, c i j ≤ 4 * (A.card : ℝ) ^ (2 - 2 / 2 ^ k : ℝ) := by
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
      positivity
    let N : V → Finset V := fun i => {j ∈ A | i ≠ j ∧ sees i j ∧ sees j i}
    set n : ℝ := (A.card : ℝ) with hn
    have hn1 : 1 ≤ n := Nat.one_le_cast.2 (Finset.card_pos.2 hne)
    have hr : (0 : ℝ) ≤ 2 - 2 / 2 ^ k := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have : 2 / 2 ^ k ≤ (2 : ℝ) := div_le_self (by norm_num) this
      linarith
    have hN (i : V) (hi : i ∈ A) : ∑ j ∈ N i, ∑ l ∈ N i, c j l ≤ 4 * n ^ (2 - 2 / 2 ^ k : ℝ) := by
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
    have key (i : V) (hi : i ∈ A) : ∑ j ∈ A, c i j ≤ 1 + 2 * n ^ (1 - 1 / 2 ^ k : ℝ) := by
      have split : ∑ j ∈ A, c i j = 1 + ∑ j ∈ N i, c i j := by
        rw [← Finset.add_sum_erase A _ hi, hd]
        congr 1
        symm
        refine Finset.sum_subset (fun j hj => ?_) fun j hj hj' => ?_
        · obtain ⟨a, b, -⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_erase.2 ⟨b.symm, a⟩
        · obtain ⟨a, b⟩ := Finset.mem_erase.1 hj
          exact h0 i j a.symm fun h => hj' (Finset.mem_filter.2 ⟨b, a.symm, h⟩)
      have e : (2 * n ^ (1 - 1 / 2 ^ k : ℝ)) ^ 2 = 4 * n ^ (2 - 2 / 2 ^ k : ℝ) := by
        have : n ^ (1 - 1 / 2 ^ k : ℝ) * n ^ (1 - 1 / 2 ^ k : ℝ) = n ^ (2 - 2 / 2 ^ k : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
        rw [← this]; ring
      have b : ∑ j ∈ N i, c i j ≤ 2 * n ^ (1 - 1 / 2 ^ k : ℝ) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [e]
        exact (hcs i (N i)).trans (hN i hi)
      linarith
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

lemma sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (h2 : Integrable (fun ω => X ω ^ 2) P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P := by
  set a := ∫ ω, X ω ∂P with ha
  have h0 : 0 ≤ ∫ ω, (X ω - a) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have e : ∫ ω, (X ω - a) ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P - 2 * a * a + a ^ 2 := by
    have : (fun ω => (X ω - a) ^ 2) = fun ω => X ω ^ 2 - 2 * a * X ω + a ^ 2 := by
      funext ω; ring
    have h3 : Integrable (fun ω => X ω ^ 2 - 2 * a * X ω) P := h2.sub (hX.const_mul _)
    rw [this, integral_add h3 (integrable_const _), integral_sub h2 (hX.const_mul _),
      integral_const_mul, integral_const]
    simp [← ha]
  nlinarith

/-- The result of player `i`, `+1` or `-1`, from the hats `x` and the guesses `a`. -/
noncomputable def res (x : V → Bool) (i : V) (a : V → Bool) : ℝ := sgn i (wins (x, a))

lemma measurable_res (x : V → Bool) (i : V) : Measurable (res x i) :=
  (measurable_sgn i).comp (measurable_wins.comp measurable_prodMk_left)

lemma abs_res (x : V → Bool) (i : V) (a : V → Bool) : |res x i a| = 1 := abs_sgn _ _

/-- The correlation of two results at the hats `x`. -/
noncomputable def cor (law : (V → Bool) → Measure (V → Bool)) (i j : V) (x : V → Bool) : ℝ :=
  ∫ a, res x i a * res x j a ∂law x

section Main

variable (law : (V → Bool) → Measure (V → Bool)) [∀ x, IsProbabilityMeasure (law x)]

lemma int_res (x : V → Bool) (i j : V) : Integrable (fun a => res x i a * res x j a) (law x) :=
  Integrable.of_bound (C := 1) ((measurable_res x i).mul (measurable_res x j)).aestronglyMeasurable
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs, abs_mul, abs_res, abs_res, mul_one])

lemma abs_cor (i j : V) (x : V → Bool) : |cor law i j x| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := law x) (C := 1)
    (f := fun a => res x i a * res x j a)
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs, abs_mul, abs_res, abs_res, mul_one])
  simpa [cor] using this

/-- The sign table of the pair `{i, j}` at the hats `x`. -/
def tab (i j : V) (x : V → Bool) (c : ({i, j} : Finset V) → Bool) : ℝ :=
  (if decide (c ⟨i, by simp⟩ = x i) then 1 else -1) *
    if decide (c ⟨j, by simp⟩ = x j) then 1 else -1

omit [∀ x, IsProbabilityMeasure (law x)] in
lemma cor_eq (i j : V) (x : V → Bool) :
    cor law i j x = ∫ c, tab i j x c ∂(law x).map ({i, j} : Finset V).restrict := by
  rw [integral_map (measurable_restr _).aemeasurable
    (measurable_of_countable (tab i j x)).aestronglyMeasurable]
  rfl

lemma aemeasurable_cor (hm : PairMeas law) (i j : V) :
    AEMeasurable (cor law i j) (hats V) := by
  have e : cor law i j = fun x => ∑ c : ({i, j} : Finset V) → Bool,
      (((law x).map ({i, j} : Finset V).restrict) {c}).toReal * tab i j x c := by
    funext x
    rw [cor_eq, integral_fintype .of_finite]
    rfl
  rw [e]
  refine Finset.aemeasurable_fun_sum _ fun c _ => AEMeasurable.mul ?_ ?_
  · exact ((Measure.measurable_coe (measurableSet_singleton c)).comp_aemeasurable
      (hm _ (Finset.card_le_two))).ennreal_toReal
  · have : Measurable fun q : Bool × Bool =>
        (if decide (c ⟨i, by simp⟩ = q.1) then (1 : ℝ) else -1) *
          if decide (c ⟨j, by simp⟩ = q.2) then 1 else -1 := measurable_of_countable _
    exact (this.comp (show Measurable fun x : V → Bool => (x i, x j) by fun_prop)).aemeasurable

lemma int_cor (hm : PairMeas law) (i j : V) : Integrable (cor law i j) (hats V) :=
  Integrable.of_bound (C := 1) (aemeasurable_cor law hm i j).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_cor law i j x)

/-- Players who do not both see each other have uncorrelated results on average over the hats. -/
lemma cor_orthogonal {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (hm : PairMeas law)
    (h : PairNoSig sees law) {i j : V} (hij : i ≠ j) (hn : ¬ (sees i j ∧ sees j i)) :
    ∫ x, cor law i j x ∂hats V = 0 := by
  wlog hji : ¬ sees j i generalizing i j
  · have := this hij.symm (fun h => hn h.symm) (fun h' => hn ⟨h', not_not.1 hji⟩)
    have e : cor law i j = cor law j i := by
      funext x; unfold cor; simp_rw [mul_comm]
    rw [e]; exact this
  have flipped : ∀ᵐ x ∂hats V, cor law i j (flip1 i x) = -cor law i j x := by
    have hu : Unseen sees ({i, j} : Finset V) i := by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hirr _
      · rw [Finset.mem_singleton.1 ha]; exact hji
    filter_upwards [h _ Finset.card_le_two i (by simp) hu] with x hx
    have e : tab i j (flip1 i x) = fun c => -tab i j x c := by
      funext c
      have hb : ∀ b d : Bool, (if decide (b = !d) then (1 : ℝ) else -1) =
          -(if decide (b = d) then (1 : ℝ) else -1) := fun b d => by
        cases b <;> cases d <;> simp
      simp only [tab, flip1, ite_true, ite_eq_right hij.symm, hb, neg_mul]
    rw [cor_eq, cor_eq, hx, e, integral_neg]
  have inv : ∫ x, cor law i j x ∂hats V = ∫ x, cor law i j (flip1 i x) ∂hats V := by
    have := integral_map (μ := hats V) (measurable_flip1 i).aemeasurable (f := cor law i j)
      (by rw [hats_map_flip1]; exact (aemeasurable_cor law hm i j).aestronglyMeasurable)
    rwa [hats_map_flip1] at this
  rw [integral_congr_ae flipped, integral_neg] at inv
  linarith

/-- The second moment of a sum of results, at fixed hats. -/
lemma sum_cor (x : V → Bool) (A B : Finset V) :
    ∑ i ∈ A, ∑ j ∈ B, cor law i j x =
      ∫ a, (∑ i ∈ A, res x i a) * ∑ j ∈ B, res x j a ∂law x := by
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int_res law x i j]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_finsetSum _ fun j _ => int_res law x i j).symm

/-- Cauchy-Schwarz for the averaged correlations. -/
lemma cor_cs (hm : PairMeas law) (i : V) (B : Finset V) :
    (∑ j ∈ B, ∫ x, cor law i j x ∂hats V) ^ 2 ≤
      ∑ j ∈ B, ∑ k ∈ B, ∫ x, cor law j k x ∂hats V := by
  have i1 : Integrable (fun x => ∑ j ∈ B, cor law i j x) (hats V) :=
    integrable_finsetSum _ fun j _ => int_cor law hm i j
  have i2 : Integrable (fun x => ∑ j ∈ B, ∑ k ∈ B, cor law j k x) (hats V) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => int_cor law hm j k
  have pt (x : V → Bool) :
      (∑ j ∈ B, cor law i j x) ^ 2 ≤ ∑ j ∈ B, ∑ k ∈ B, cor law j k x := by
    set S : (V → Bool) → ℝ := fun a => ∑ j ∈ B, res x j a with hS
    have mS : Measurable S := Finset.measurable_fun_sum _ fun j _ => measurable_res x j
    have bS (a : V → Bool) : |S a| ≤ B.card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp [abs_res]
    have e1 : ∑ j ∈ B, cor law i j x = ∫ a, res x i a * S a ∂law x := by
      have := sum_cor law x {i} B
      simpa [hS] using this
    have e2 : ∑ j ∈ B, ∑ k ∈ B, cor law j k x = ∫ a, (res x i a * S a) ^ 2 ∂law x := by
      rw [sum_cor]
      congr 1; funext a
      rw [mul_pow, ← sq_abs (res x i a), abs_res, one_pow, one_mul, sq]
    have bd (a : V → Bool) : |res x i a * S a| ≤ B.card := by
      rw [abs_mul, abs_res, one_mul]; exact bS a
    rw [e1, e2]
    have mP : AEStronglyMeasurable (fun a => res x i a * S a) (law x) :=
      ((measurable_res x i).mul mS).aestronglyMeasurable
    refine sq_integral_le (Integrable.of_bound mP (B.card : ℝ) (ae_of_all _ fun a => bd a))
      (Integrable.of_bound (mP.pow 2) ((B.card : ℝ) ^ 2) (ae_of_all _ fun a => ?_))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bd a) 2
  have sq : Integrable (fun x => (∑ j ∈ B, cor law i j x) ^ 2) (hats V) := by
    refine Integrable.of_bound (i1.aestronglyMeasurable.pow 2) ((B.card : ℝ) ^ 2)
      (ae_of_all _ fun x => ?_)
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => (Real.norm_eq_abs _).le.trans (abs_cor law i j x)).trans ?_
    simp
  have h := (sq_integral_le i1 sq).trans (integral_mono sq i2 pt)
  rw [integral_finsetSum _ fun j _ => int_cor law hm i j,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => int_cor law hm j k] at h
  simp_rw [integral_finsetSum _ fun k (_ : k ∈ B) => int_cor law hm _ k] at h
  exact h

/-- **The one-half limit when only two-player marginals are measurable.** -/
theorem share_tendsto_half_pairMarginals {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (k : ℕ)
    (hk : ∀ C : Finset V, MutualClique sees C → C.card ≤ k) (hm : PairMeas law)
    (h : PairNoSig sees law) (u : ℕ → V) (hu : Function.Injective u) :
    ∀ᵐ x ∂hats V, ∀ᵐ a ∂law x,
      Tendsto (fun n : ℕ => (winCount u n (x, a) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  set S : (V → Bool) → ℕ → (V → Bool) → ℝ := fun x n a => ∑ m ∈ Finset.range n, res x (u m) a
    with hS
  set G : ℕ → (V → Bool) → ℝ := fun n x =>
    ∑ i ∈ (Finset.range n).image u, ∑ j ∈ (Finset.range n).image u, cor law i j x with hG
  have eG (n : ℕ) (x : V → Bool) : G n x = ∫ a, S x n a ^ 2 ∂law x := by
    rw [hG]; simp only []
    rw [sum_cor]
    congr 1; funext a
    rw [sq, hS]; simp only [Finset.sum_image fun a _ b _ hab => hu hab]
  have diag (i : V) : ∫ x, cor law i i x ∂hats V = 1 := by
    have : cor law i i = fun _ => (1 : ℝ) := by
      funext x
      have : (fun a => res x i a * res x i a) = fun _ => (1 : ℝ) := by
        funext a; rw [← abs_mul_abs_self, abs_res, mul_one]
      simp [cor, this]
    simp [this]
  have iG (n : ℕ) : Integrable (G n) (hats V) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int_cor law hm i j
  have bound (n : ℕ) : ∫ x, G n x ∂hats V ≤ 4 * (n : ℝ) ^ (2 - 2 / 2 ^ k : ℝ) := by
    have := corr_bound (sees := sees) (c := fun i j => ∫ x, cor law i j x ∂hats V) diag
      (fun i j hij hn => cor_orthogonal law hirr hm h hij hn) (cor_cs law hm) k
      ((Finset.range n).image u) fun C _ hC => hk C hC
    rw [Finset.card_image_of_injective _ hu, Finset.card_range] at this
    refine le_of_eq_of_le ?_ this
    rw [hG]; simp only []
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int_cor law hm i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => int_cor law hm i j
  let N : ℕ → ℕ := fun j => (j + 1) ^ 2 ^ k
  have G0 (n : ℕ) (x : V → Bool) : 0 ≤ G n x := by
    rw [eG]; exact integral_nonneg fun a => sq_nonneg _
  have b2 (j : ℕ) : ∫ x, G (N j) x / (N j : ℝ) ^ 2 ∂hats V ≤ 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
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
  have mG (j : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (G (N j) x / (N j : ℝ) ^ 2)) (hats V) :=
    ((iG _).aemeasurable.div_const _).ennreal_ofReal
  have summ : ∫⁻ x, ∑' j, ENNReal.ofReal (G (N j) x / (N j : ℝ) ^ 2) ∂hats V ≠ ∞ := by
    rw [lintegral_tsum mG]
    have hs : Summable fun j : ℕ => 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      exact (by simpa using this : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2).mul_left 4
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((iG _).div_const _)
      (ae_of_all _ fun x => div_nonneg (G0 _ x) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (b2 j)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum mG) summ] with x hx
  have mS (n : ℕ) : Measurable (S x n) :=
    Finset.measurable_fun_sum _ fun m _ => measurable_res x _
  have mT (j : ℕ) : Measurable fun a => ENNReal.ofReal ((S x (N j) a / N j) ^ 2) :=
    (((mS _).div_const _).pow_const 2).ennreal_ofReal
  have each (j : ℕ) : ∫⁻ a, ENNReal.ofReal ((S x (N j) a / N j) ^ 2) ∂law x =
      ENNReal.ofReal (G (N j) x / (N j : ℝ) ^ 2) := by
    have i2 : Integrable (fun a => (S x (N j) a / N j) ^ 2) (law x) := by
      refine Integrable.of_bound (((mS _).div_const _).pow_const 2).aestronglyMeasurable
        (((N j : ℝ) / N j) ^ 2) (ae_of_all _ fun a => ?_)
      rw [norm_pow, norm_div, Real.norm_natCast]
      refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) 2
      refine (norm_sum_le _ _).trans ?_
      simp [abs_res]
    rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun a => sq_nonneg _), eG]
    simp_rw [div_pow]
    rw [integral_div]
  have fin : ∫⁻ a, ∑' j, ENNReal.ofReal ((S x (N j) a / N j) ^ 2) ∂law x ≠ ∞ := by
    rw [lintegral_tsum fun j => (mT j).aemeasurable, tsum_congr each]
    exact hx.ne
  filter_upwards [ae_lt_top (Measurable.tsum mT) fin] with a ha
  have t0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top ha.ne
  have t1 : Tendsto (fun j => (S x (N j) a / N j) ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t0
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have t2 : Tendsto (fun j => S x (N j) a / N j) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp t1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
  refine share_of_score (u := u) (p := (x, a))
    (average_of_powers (S := fun n => S x n a) (fun n => ?_) (2 ^ k) (by positivity) t2)
  simp [hS, Finset.sum_range_succ, abs_res]

/-- **The pair theorem under almost-everywhere measurability of the model.** A Markov kernel equal
to the model for almost every `x` exists, and under every such kernel the share tends to `1/2`. -/
theorem share_tendsto_half_aemeasurable {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (k : ℕ)
    (hk : ∀ C : Finset V, MutualClique sees C → C.card ≤ k) (hm : AEMeasurable law (hats V))
    (h : PairNoSig sees law) (u : ℕ → V) (hu : Function.Injective u) :
    (∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ ∀ᵐ x ∂hats V, κ x = law x) ∧
      ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → (∀ᵐ x ∂hats V, κ x = law x) →
        ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have pm : PairMeas law := fun F _ =>
    (Measure.measurable_map _ (measurable_restr F)).comp_aemeasurable hm
  constructor
  · have hfe : ∀ᵐ x ∂hats V, law x = hm.mk _ x := hm.ae_eq_mk
    have hf : Measurable (hm.mk _) := hm.measurable_mk
    set f := hm.mk _
    have hs : MeasurableSet {x | f x Set.univ = 1} :=
      ((Measure.measurable_coe MeasurableSet.univ).comp hf) (measurableSet_singleton 1)
    let g : (V → Bool) → Measure (V → Bool) := fun x =>
      if f x Set.univ = 1 then f x else Measure.dirac (fun _ => false)
    have hg : Measurable g := Measurable.ite hs hf measurable_const
    refine ⟨⟨g, hg⟩, ⟨fun x => ⟨?_⟩⟩, ?_⟩
    · change g x Set.univ = 1
      by_cases h1 : f x Set.univ = 1 <;> simp [g, h1]
    · filter_upwards [hfe] with x hx
      change g x = law x
      have h1 : f x Set.univ = 1 := by rw [← hx]; exact measure_univ
      simp [g, h1, hx]
  · intro κ _ hκ
    have main := share_tendsto_half_pairMarginals law hirr k hk pm h u hu
    have mw (n : ℕ) : Measurable fun p : (V → Bool) × (V → Bool) => (winCount u n p : ℝ) := by
      have e : (fun p : (V → Bool) × (V → Bool) => (winCount u n p : ℝ)) = fun p =>
          ∑ m ∈ Finset.range n, if wins p (u m) then (1 : ℝ) else 0 := by
        funext p
        simp [winCount, wins, Finset.sum_boole]
      rw [e]
      exact Finset.measurable_fun_sum _ fun m _ => (measurable_of_countable
        fun b : Bool => if b then (1 : ℝ) else 0).comp
          ((measurable_pi_apply (u m)).comp measurable_wins)
    refine (Measure.ae_compProd_iff (measurableSet_tendsto _ fun n => (mw n).div_const _)).2 ?_
    filter_upwards [main, hκ] with x hx e
    rw [e]; exact hx

end Main

/-- The chain of the infinite hat game: player `i` sees exactly the hats after its own. -/
theorem chain_share_tendsto_half (law : (ℕ → Bool) → Measure (ℕ → Bool))
    [∀ x, IsProbabilityMeasure (law x)] (hm : PairMeas law) (h : PairNoSig (· < ·) law) :
    ∀ᵐ x ∂hats ℕ, ∀ᵐ a ∂law x,
      Tendsto (fun n : ℕ => (winCount id n (x, a) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  refine share_tendsto_half_pairMarginals law (sees := (· < ·)) (fun i => lt_irrefl i) 1
    (fun C hC => ?_) hm h id Function.injective_id
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  by_contra hne
  have := hC i hi j hj hne
  omega

/-- Non-vacuity of the pair theorem: the hypotheses hold for every sight relation. -/
theorem hypotheses_satisfiable (sees : V → V → Prop) :
    ∃ law : (V → Bool) → Measure (V → Bool), (∀ x, IsProbabilityMeasure (law x)) ∧
      AEMeasurable law (hats V) ∧ PairMeas law ∧ PairNoSig sees law := by
  obtain ⟨κ, hm, h⟩ := R3.H3L.Pair.hypotheses_satisfiable sees
  exact ⟨κ, fun x => hm.isProbabilityMeasure x, κ.measurable.aemeasurable,
    fun F _ => ((Measure.measurable_map _ (measurable_restr F)).comp κ.measurable).aemeasurable, h⟩

end R4.H4L.PairWeak

#print axioms R4.H4L.PairWeak.share_tendsto_half_pairMarginals
#print axioms R4.H4L.PairWeak.share_tendsto_half_aemeasurable
#print axioms R4.H4L.PairWeak.chain_share_tendsto_half
#print axioms R4.H4L.PairWeak.hypotheses_satisfiable
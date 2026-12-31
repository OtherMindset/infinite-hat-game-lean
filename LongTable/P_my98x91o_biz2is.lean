import LongTable.P_my98s5n6_x59lg2
import LongTable.P_my98v0hb_fneleb
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The largest mean square of the score sum, up to the factor `2/π`

For a finite set `A` of players, `gramMax sees A` is the supremum of the sum of the entries of a
positive semidefinite matrix on `A` with unit diagonal that vanishes at distinct players who do not
both see each other. The supremum of `E (∑_{i ∈ A} s_i)^2` over measurable no-signalling models lies
between `(2/π) gramMax` and `gramMax`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical MatrixOrder

namespace R3.H3

variable {V : Type*}

/-- Correlation patterns allowed by sight: positive semidefinite, unit diagonal, zero at distinct
players who do not both see each other. -/
structure IsSightGram (sees : V → V → Prop) (A : Finset V) (M : Matrix A A ℝ) : Prop where
  psd : M.PosSemidef
  diag : ∀ i, M i i = 1
  zero : ∀ i j : A, i ≠ j → ¬ (sees i j ∧ sees j i) → M i j = 0

/-- The largest entry sum of an allowed correlation pattern. -/
noncomputable def gramMax (sees : V → V → Prop) (A : Finset V) : ℝ :=
  sSup {r | ∃ M : Matrix A A ℝ, IsSightGram sees A M ∧ r = ∑ i, ∑ j, M i j}

/-- **Upper half.** The correlations of the scores form an allowed pattern whose entry sum is the
mean square. -/
theorem model_gram {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (κ : Kernel (V → Bool) (V → Bool))
    [IsMarkovKernel κ] (h : NoSig sees κ) (A : Finset V) :
    ∃ M : Matrix A A ℝ, IsSightGram sees A M ∧ meanSquare κ A = ∑ i, ∑ j, M i j := by
  have hint (i j : V) : Integrable (fun w => sgn i w * sgn j w) (winLaw κ) :=
    integrable_mul_sign measurable_sgn abs_sgn i j
  have quad (c : A → ℝ) : ∑ i, ∑ j, c i * c j * ∫ w, sgn i.1 w * sgn j.1 w ∂winLaw κ =
      ∫ w, (∑ i, c i * sgn i.1 w) ^ 2 ∂winLaw κ := by
    simp_rw [sq, Finset.sum_mul_sum]
    have e (i j : A) (w : V → Bool) : c i * sgn i.1 w * (c j * sgn j.1 w) =
        c i * c j * (sgn i.1 w * sgn j.1 w) := by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i.1 j.1).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hint i.1 j.1).const_mul _]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  refine ⟨Matrix.of fun i j => ∫ w, sgn i.1 w * sgn j.1 w ∂winLaw κ, ⟨?_, fun i => ?_, fun i j hij hn => ?_⟩, ?_⟩
  · refine .of_dotProduct_mulVec_nonneg ?_ fun c => ?_
    · ext i j; simp [Matrix.conjTranspose_apply, mul_comm]
    · have : star c ⬝ᵥ (Matrix.mulVec (Matrix.of fun i j : A => ∫ w, sgn i.1 w * sgn j.1 w ∂winLaw κ) c) =
          ∑ i, ∑ j, c i * c j * ∫ w, sgn i.1 w * sgn j.1 w ∂winLaw κ := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Pi.star_apply, star_trivial]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [this, quad]
      exact integral_nonneg fun w => sq_nonneg _
  · have : (fun w => sgn i.1 w * sgn i.1 w) = fun _ => (1 : ℝ) := by
      funext w; rw [← abs_mul_abs_self, abs_sgn]; norm_num
    simp only [Matrix.of_apply, this]; simp
  · exact sgn_orthogonal hirr (winLaw_sightSym κ h.flip) (fun e => hij (Subtype.ext e)) hn
  · have := quad fun _ => 1
    simp only [one_mul] at this
    refine Eq.trans ?_ this.symm
    rw [meanSquare_eq]
    congr 1
    funext w
    rw [← Finset.sum_coe_sort A]

/-! ## The lower half: signs of Gaussian projections -/

section Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Player `v ∈ A` wins iff the projection of the Gaussian point on its vector is positive; the
other players win on independent fair coins. -/
noncomputable def gaussWins (A : Finset V) (vec : V → E) (q : E × (V → Bool)) : V → Bool :=
  fun v => if v ∈ A then decide (0 < inner ℝ (vec v) q.1) else q.2 v

omit [FiniteDimensional ℝ E] in
lemma measurable_gaussWins (A : Finset V) (vec : V → E) : Measurable (gaussWins A vec) := by
  refine Measurable.of_eval fun v => ?_
  unfold gaussWins
  by_cases hv : v ∈ A
  · simp only [hv, ite_true]
    have : MeasurableSet {q : E × (V → Bool) | 0 < inner ℝ (vec v) q.1} :=
      measurableSet_lt measurable_const (by fun_prop)
    refine measurable_to_bool ?_
    convert this using 1
    ext q; simp
  · simp only [hv, ite_false]
    exact (measurable_pi_apply v).comp measurable_snd

noncomputable def gaussLaw (A : Finset V) (vec : V → E) : Measure (V → Bool) :=
  ((stdGaussian E).prod (hats V)).map (gaussWins A vec)

instance (A : Finset V) (vec : V → E) : IsProbabilityMeasure (gaussLaw A vec) :=
  ⟨by rw [gaussLaw, Measure.map_apply (measurable_gaussWins A vec) .univ]; simp⟩

theorem gaussLaw_sightSym {sees : V → V → Prop} (A : Finset V) (vec : V → E)
    (h1 : ∀ i ∈ A, ‖vec i‖ = 1)
    (h0 : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ (sees i j ∧ sees j i) → inner ℝ (vec i) (vec j) = 0) :
    SightSym sees (gaussLaw A vec) := by
  intro F i hiF hi
  have mg := measurable_gaussWins (E := E) A vec
  have mr := measurable_restr F
  have mf := measurable_flip1 (V := V) i
  by_cases hA : i ∈ A
  · let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ vec i)ᗮ.reflection
    have pR : MeasurePreserving (Prod.map R (id : (V → Bool) → _))
        ((stdGaussian E).prod (hats V)) ((stdGaussian E).prod (hats V)) :=
      (MeasurePreserving.mk R.continuous.measurable (stdGaussian_map R)).prod (.id _)
    have Ri : R (vec i) = -vec i := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
    have Rj (j : V) (hj : j ∈ F) (hjA : j ∈ A) (hne : j ≠ i) : R (vec j) = vec j := by
      refine Submodule.reflection_mem_subspace_eq_self ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact h0 i hA j hjA hne.symm fun h => hi j hj h.2
    have inn (v g : E) : inner ℝ v (R g) = inner ℝ (R v) g := by
      conv_lhs => rw [← Submodule.reflection_reflection (ℝ ∙ vec i)ᗮ v]
      exact R.inner_map_map (R v) g
    have hne : vec i ≠ 0 := fun e => by simpa [e] using h1 i hA
    have ae : ∀ᵐ q ∂(stdGaussian E).prod (hats V), inner ℝ (vec i) q.1 ≠ (0 : ℝ) := by
      have := R3.H3L.Gauss.gauss_hyperplane (vec i) hne
      have h2 : ∀ᵐ g ∂stdGaussian E, inner ℝ (vec i) g ≠ (0 : ℝ) := by
        rw [ae_iff]; simpa using this
      exact Measure.quasiMeasurePreserving_fst.ae h2
    have e1 : (F.restrict ∘ flip1 i ∘ gaussWins A vec) =ᵐ[(stdGaussian E).prod (hats V)]
        F.restrict ∘ gaussWins A vec ∘ Prod.map R id := by
      filter_upwards [ae] with q hq
      funext k
      by_cases hk : k.1 = i
      · simp only [Function.comp, Finset.restrict, flip1, gaussWins, hk, hA, ite_true, Prod.map_fst,
          inn, Ri, inner_neg_left]
        rcases lt_or_gt_of_ne hq with h | h
        · simp [h, h.le]
        · simp [h, h.le]
      · by_cases hkA : k.1 ∈ A
        · simp [Finset.restrict, flip1, gaussWins, hk, hkA, inn, Rj k k.2 hkA hk]
        · simp [Finset.restrict, flip1, gaussWins, hk, hkA]
    rw [gaussLaw, Measure.map_map mf mg, Measure.map_map mr (mf.comp mg), Measure.map_congr e1,
      Measure.map_map mr mg, ← Function.comp_assoc,
      ← Measure.map_map (mr.comp mg) pR.measurable, pR.map_eq]
  · have pR : MeasurePreserving (Prod.map (id : E → E) (flip1 i))
        ((stdGaussian E).prod (hats V)) ((stdGaussian E).prod (hats V)) :=
      (MeasurePreserving.id _).prod ⟨mf, hats_map_flip1 i⟩
    have e1 : flip1 i ∘ gaussWins A vec = gaussWins A vec ∘ Prod.map (id : E → E) (flip1 i) := by
      funext q k
      by_cases hk : k = i
      · subst hk; simp [flip1, gaussWins, hA]
      · simp [flip1, gaussWins, hk]
    rw [gaussLaw, Measure.map_map mf mg, e1, ← Measure.map_map mg pR.measurable, pR.map_eq]

theorem gaussLaw_meanSquare (A : Finset V) (vec : V → E) (h1 : ∀ i ∈ A, ‖vec i‖ = 1) :
    2 / Real.pi * ‖∑ i ∈ A, vec i‖ ^ 2 ≤ ∫ w, (∑ i ∈ A, sgn i w) ^ 2 ∂gaussLaw A vec := by
  set γ := stdGaussian E
  set z := ∑ i ∈ A, vec i
  let s : V → E → ℝ := fun i g => if 0 < inner ℝ (vec i) g then 1 else -1
  have ms (i : V) : Measurable (s i) :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const
  have as (i : V) (g : E) : |s i g| = 1 := by simp only [s]; split_ifs <;> simp
  let S : E → ℝ := fun g => ∑ i ∈ A, s i g
  have mS : Measurable S := Finset.measurable_fun_sum _ fun i _ => ms i
  have e1 : ∫ w, (∑ i ∈ A, sgn i w) ^ 2 ∂gaussLaw A vec = ∫ g, S g ^ 2 ∂γ := by
    rw [gaussLaw, integral_map (measurable_gaussWins A vec).aemeasurable
      ((Finset.measurable_fun_sum A fun i _ => measurable_sgn i).pow_const 2).aestronglyMeasurable]
    have (q : E × (V → Bool)) : (∑ i ∈ A, sgn i (gaussWins A vec q)) ^ 2 = S q.1 ^ 2 := by
      congr 1
      exact Finset.sum_congr rfl fun i hi => by simp [sgn, gaussWins, hi, s]
    simp_rw [this]
    rw [integral_fun_fst (fun g => S g ^ 2)]
    simp [γ]
  have iS : Integrable (fun g => S g ^ 2) γ := integrable_sq_sum ms as A
  have iZ : Integrable (fun g => (inner ℝ z g) ^ 2) γ := by
    have : MemLp (fun g => inner ℝ z g) 2 γ := (IsGaussian.memLp_two_id (μ := γ)).const_inner z
    exact this.integrable_sq
  have iZ1 : Integrable (fun g => (inner ℝ z g : ℝ)) γ :=
    (IsGaussian.integrable_id (μ := γ)).const_inner z
  have isZ (i : V) : Integrable (fun g => s i g * inner ℝ z g) γ :=
    iZ1.bdd_mul (c := 1) (ms i).aestronglyMeasurable (ae_of_all _ fun g => (as i g).le)
  set c := √(2 / Real.pi)
  have hc : c ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have e2 : ∫ g, S g * inner ℝ z g ∂γ = c * ‖z‖ ^ 2 := by
    simp only [S, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => isZ i]
    rw [Finset.sum_congr rfl fun i hi => R3.H3L.Gauss.gauss_sign_mul (vec i) z (h1 i hi),
      ← Finset.mul_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  have iSZ : Integrable (fun g => S g * inner ℝ z g) γ := by
    simp only [S, Finset.sum_mul]; exact integrable_finsetSum _ fun i _ => isZ i
  have h2 : 0 ≤ ∫ g, (S g - c * inner ℝ z g) ^ 2 ∂γ := integral_nonneg fun g => sq_nonneg _
  have e3 : ∫ g, (S g - c * inner ℝ z g) ^ 2 ∂γ = ∫ g, S g ^ 2 ∂γ - c ^ 2 * ‖z‖ ^ 2 := by
    have (g : E) : (S g - c * inner ℝ z g) ^ 2 =
        S g ^ 2 - 2 * c * (S g * inner ℝ z g) + c ^ 2 * (inner ℝ z g) ^ 2 := by ring
    simp_rw [this]
    have i3 : Integrable (fun g => S g ^ 2 - 2 * c * (S g * inner ℝ z g)) γ :=
      iS.sub (iSZ.const_mul _)
    rw [integral_add i3 (iZ.const_mul _), integral_sub iS (iSZ.const_mul _), integral_const_mul,
      integral_const_mul, e2, R3.H3L.Gauss.gauss_sq]
    ring
  rw [e1, ← hc]
  linarith

end Gauss

/-- A positive semidefinite matrix is the Gram matrix of vectors. -/
lemma exists_vectors {A : Finset V} {M : Matrix A A ℝ} (hM : M.PosSemidef) :
    ∃ vec : V → EuclideanSpace ℝ A, ∀ i j : A, inner ℝ (vec i) (vec j) = M i j := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM.nonneg
  refine ⟨fun v => if hv : v ∈ A then WithLp.toLp 2 fun k => B k ⟨v, hv⟩ else 0, fun i j => ?_⟩
  simp only [i.2, j.2, dite_true]
  rw [hB, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mul_apply, dotProduct, mul_comm, Matrix.star_apply]

/-- **Lower half.** Every allowed pattern is realised up to the factor `2/π` by a measurable
no-signalling model. -/
theorem gram_model {sees : V → V → Prop} {A : Finset V} {M : Matrix A A ℝ}
    (hM : IsSightGram sees A M) : ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧
      NoSig sees κ ∧ 2 / Real.pi * ∑ i, ∑ j, M i j ≤ meanSquare κ A := by
  obtain ⟨vec, hvec⟩ := exists_vectors hM.psd
  have h1 (i : V) (hi : i ∈ A) : ‖vec i‖ = 1 := by
    have := hvec ⟨i, hi⟩ ⟨i, hi⟩
    rw [hM.diag, real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (vec i)]
  have h0 : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ (sees i j ∧ sees j i) → inner ℝ (vec i) (vec j) = 0 :=
    fun i hi j hj hij hn => by
      rw [hvec ⟨i, hi⟩ ⟨j, hj⟩]
      exact hM.zero _ _ (fun e => hij (congrArg Subtype.val e)) hn
  obtain ⟨κ, hm, hκ, hw⟩ := (win_laws_exactly sees (gaussLaw A vec)).2 (gaussLaw_sightSym A vec h1 h0)
  refine ⟨κ, hm, hκ, ?_⟩
  rw [meanSquare_eq, hw]
  refine le_trans (le_of_eq ?_) (gaussLaw_meanSquare A vec h1)
  congr 1
  rw [← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, ← Finset.sum_coe_sort A]
  exact Finset.sum_congr rfl fun j _ => (hvec i j).symm

/-- The entry sum of an allowed pattern is at most `(π/2) |A|^2`, so the supremum defining `gramMax`
is over a bounded set. -/
lemma gram_bddAbove (sees : V → V → Prop) (A : Finset V) :
    BddAbove {r | ∃ M : Matrix A A ℝ, IsSightGram sees A M ∧ r = ∑ i, ∑ j, M i j} := by
  refine ⟨Real.pi / 2 * (A.card : ℝ) ^ 2, ?_⟩
  rintro r ⟨M, hM, rfl⟩
  obtain ⟨κ, hm, -, h⟩ := gram_model hM
  have h2 := h.trans (meanSquare_le κ A)
  have hp := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at h2
  linarith

/-- **The largest mean square over all models, up to `2/π`.** -/
theorem modelMax_bounds {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (A : Finset V) :
    2 / Real.pi * gramMax sees A ≤ modelMax sees A ∧ modelMax sees A ≤ gramMax sees A := by
  have hp := Real.pi_pos
  obtain ⟨κ₀, hm₀, h₀, -⟩ := exists_noSig sees
  constructor
  · obtain ⟨M₀, hM₀, -⟩ := model_gram hirr κ₀ h₀ A
    rw [← le_div_iff₀' (by positivity)]
    refine csSup_le ⟨_, M₀, hM₀, rfl⟩ ?_
    rintro r ⟨M, hM, rfl⟩
    rw [le_div_iff₀' (by positivity)]
    obtain ⟨κ, hm, hκ, h⟩ := gram_model hM
    exact h.trans (meanSquare_le_modelMax κ hκ A)
  · refine csSup_le ⟨_, κ₀, hm₀, h₀, rfl⟩ ?_
    rintro r ⟨κ, _, hκ, rfl⟩
    obtain ⟨M, hM, e⟩ := model_gram hirr κ hκ A
    exact le_csSup (gram_bddAbove sees A) ⟨M, hM, e⟩

lemma score_sum_eq (u : ℕ → V) (n : ℕ) (p : (V → Bool) × (V → Bool)) :
    ∑ m ∈ Finset.range n, sgn (u m) (wins p) = 2 * (winCount u n p : ℝ) - n := by
  have e (m : ℕ) : sgn (u m) (wins p) = 2 * (if p.2 (u m) = p.1 (u m) then 1 else 0) - 1 := by
    by_cases hp : p.2 (u m) = p.1 (u m) <;> simp [sgn, wins, hp]; norm_num
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [winCount]

/-- **Uniform mean-square criterion for one sequence of players.** The mean-square distance of the
share from `1/2` tends to `0` uniformly over all measurable no-signalling models iff
`gramMax` of the first `n` players is `o(n^2)`. (`share - 1/2 = (score sum) / (2 n)`.) -/
theorem uniform_meanSquare_iff {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (u : ℕ → V) :
    Tendsto (fun n : ℕ => modelMax sees ((Finset.range n).image u) / (n : ℝ) ^ 2) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => gramMax sees ((Finset.range n).image u) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hp := Real.pi_pos
  have hb (n : ℕ) := modelMax_bounds hirr ((Finset.range n).image u)
  have h0 (A : Finset V) : 0 ≤ modelMax sees A := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨κ, _, -, rfl⟩
    exact integral_nonneg fun p => sq_nonneg _
  constructor
  · intro h
    have h2 := h.const_mul (Real.pi / 2)
    rw [mul_zero] at h2
    refine squeeze_zero (fun n => div_nonneg ((h0 _).trans (hb n).2) (sq_nonneg _)) (fun n => ?_) h2
    rw [← mul_div_assoc]
    gcongr
    have := (hb n).1
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at this
    linarith
  · intro h
    exact squeeze_zero (fun n => div_nonneg (h0 _) (sq_nonneg _))
      (fun n => div_le_div_of_nonneg_right (hb n).2 (sq_nonneg _)) h

/-- **Mean-square criterion for one sequence of distinct players.** For every measurable no-signalling
model the share of winners tends to `1/2` in mean square iff `gramMax` of the first `n` players is
`o(n^2)`. -/
theorem meanSquare_iff {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) (u : ℕ → V)
    (hu : Function.Injective u) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      Tendsto (fun n : ℕ => ∫ p, ((winCount u n p : ℝ) / n - 1 / 2) ^ 2 ∂play κ) atTop (𝓝 0)) ↔
      Tendsto (fun n : ℕ => gramMax sees ((Finset.range n).image u) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  rw [← uniform_meanSquare_iff hirr u, ← each_model_iff_uniform u hu]
  refine forall_congr' fun κ => forall₂_congr fun _ _ => ?_
  have e (n : ℕ) (hn : 0 < n) : ∫ p, ((winCount u n p : ℝ) / n - 1 / 2) ^ 2 ∂play κ =
      1 / 4 * (meanSquare κ ((Finset.range n).image u) / (n : ℝ) ^ 2) := by
    rw [meanSquare, ← integral_div, ← integral_const_mul]
    congr 1
    funext p
    rw [Finset.sum_image fun _ _ _ _ e => hu e, score_sum_eq]
    field_simp
    ring
  constructor
  · intro h
    have h2 := h.const_mul 4
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [e n hn]; ring
  · intro h
    have h2 := h.const_mul (1 / 4)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [e n hn]

/-- Known case: with no mutual pair in `A`, as in the chain, `gramMax` is the number of players. -/
theorem gramMax_of_no_mutual {sees : V → V → Prop} {A : Finset V}
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ (sees i j ∧ sees j i)) : gramMax sees A = A.card := by
  have key (M : Matrix A A ℝ) (hM : IsSightGram sees A M) : ∑ i, ∑ j, M i j = A.card := by
    have (i : A) : ∑ j, M i j = 1 := by
      rw [Finset.sum_eq_single i (fun j _ hj => hM.zero i j hj.symm
        (h i i.2 j j.2 fun e => hj (Subtype.ext e).symm)) (by simp), hM.diag]
    rw [Finset.sum_congr rfl fun i _ => this i]; simp
  have e : {r | ∃ M : Matrix A A ℝ, IsSightGram sees A M ∧ r = ∑ i, ∑ j, M i j} = {(A.card : ℝ)} := by
    ext r
    constructor
    · rintro ⟨M, hM, rfl⟩; exact key M hM
    · rintro rfl
      have h1 : IsSightGram sees A 1 :=
        ⟨Matrix.PosSemidef.one, fun i => by simp, fun i j hij _ => by simp [hij]⟩
      exact ⟨1, h1, (key 1 h1).symm⟩
  rw [gramMax, e, csSup_singleton]

/-- Known case: on a mutual clique `gramMax` is at least `|A|^2` (all entries `1`). -/
theorem sq_le_gramMax_of_clique {sees : V → V → Prop} {A : Finset V} (h : MutualClique sees A) :
    (A.card : ℝ) ^ 2 ≤ gramMax sees A := by
  refine le_csSup (gram_bddAbove sees A) ⟨Matrix.of fun _ _ => 1, ⟨?_, fun i => rfl, fun i j hij hn =>
    absurd (h i i.2 j j.2 fun e => hij (Subtype.ext e)) hn⟩, by simp [sq]⟩
  refine .of_dotProduct_mulVec_nonneg (by ext i j; simp [Matrix.conjTranspose_apply]) fun c => ?_
  have : star c ⬝ᵥ (Matrix.mulVec (Matrix.of fun _ _ : A => (1 : ℝ)) c) = (∑ i, c i) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, sq, Finset.sum_mul]
  rw [this]
  exact sq_nonneg _

end R3.H3

#print axioms R3.H3.modelMax_bounds
#print axioms R3.H3.model_gram
#print axioms R3.H3.gram_model
#print axioms R3.H3.uniform_meanSquare_iff
#print axioms R3.H3.meanSquare_iff
#print axioms R3.H3.gramMax_of_no_mutual
#print axioms R3.H3.sq_le_gramMax_of_clique
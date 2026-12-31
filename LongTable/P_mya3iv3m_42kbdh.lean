import LongTable.P_my9ar4tm_5r4ypx
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The largest mean square of the number of winners encodes 3-colourability

For a finite graph `G` on `V` the players are `V × Fin 3`. Player `p` sees player `q` iff
`p.1 ≠ q.1` and not (`p.2 = q.2` and `p.1`, `q.1` are adjacent in `G`). In every measurable
no-signalling model the mean square of the sum of the scores (`1` for a win, `-1` for a loss) is at
most `3 |V|^2`, and some model attains this value iff `G` has a proper colouring with 3 colours.

Definitions from imported posts: `hats`, `wins`, `play`, `winLaw`, `NoSig`, `SightSym` (#my97tcuq-zapemp),
`sgn` (#my984gzr-7yk627), `meanSquare`, `modelMax` (#my98s5n6-x59lg2), `coinLaw` (#my9ar4tm-5r4ypx).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
open R3.H3

namespace R6.H6.Colour

variable {V : Type*}

/-- Who sees whom: `p` sees `q` when they belong to different vertices, unless they have the same
index and their vertices are adjacent. -/
def seesC (G : SimpleGraph V) (p q : V × Fin 3) : Prop :=
  p.1 ≠ q.1 ∧ ¬ (p.2 = q.2 ∧ G.Adj p.1 q.1)

lemma seesC_irrefl (G : SimpleGraph V) (p : V × Fin 3) : ¬ seesC G p p := fun h => h.1 rfl

/-- The sum of the scores of the three players of `v`. -/
noncomputable def X (v : V) (w : V × Fin 3 → Bool) : ℝ := ∑ k, sgn (v, k) w

lemma measurable_X (v : V) : Measurable (X v) := Finset.measurable_fun_sum _ fun _ _ => measurable_sgn _

/-- Integer sign of a result. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

lemma sgn_eq (p : V × Fin 3) (w : V × Fin 3 → Bool) : sgn p w = (sg (w p) : ℝ) := by
  unfold sgn sg; split_ifs <;> simp

/-- A combination of products of two scores that detects a clash at index `k`. -/
def R (a b : Fin 3 → Bool) (k : Fin 3) : ℤ :=
  2 * (sg (a k) * sg (b k)) + sg (a (k + 1)) * sg (a (k + 2)) + sg (b (k + 1)) * sg (b (k + 2))
    - sg (a k) * sg (a (k + 1)) - sg (a k) * sg (a (k + 2))
    - sg (b k) * sg (b (k + 1)) - sg (b k) * sg (b (k + 2))

/-- On triples with equal sums the combination is nonnegative, and positive when index `k` is the
odd one out in both. -/
lemma R_spec : ∀ a b : Fin 3 → Bool, (∑ k, sg (a k)) = ∑ k, sg (b k) → ∀ k,
    0 ≤ R a b k ∧ ((a k ≠ a (k + 1) ∧ a k ≠ a (k + 2) ∧ b k ≠ b (k + 1) ∧ b k ≠ b (k + 2)) →
      0 < R a b k) := by
  decide +kernel

/-- A triple whose sum is not `3` or `-3` has an odd one out. -/
lemma exists_odd : ∀ a : Fin 3 → Bool, (∑ k, sg (a k)) ^ 2 < 9 →
    ∃ k, a k ≠ a (k + 1) ∧ a k ≠ a (k + 2) := by
  decide +kernel

section Law

variable {G : SimpleGraph V} {μ : Measure (V × Fin 3 → Bool)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma pair_zero (h : SightSym (seesC G) μ) {p q : V × Fin 3} (hpq : p ≠ q) (hn : ¬ seesC G p q) :
    ∫ w, sgn p w * sgn q w ∂μ = 0 :=
  sgn_orthogonal (seesC_irrefl G) h hpq fun e => hn e.1

lemma int_mul (p q : V × Fin 3) : Integrable (fun w => sgn p w * sgn q w) μ :=
  integrable_mul_sign measurable_sgn abs_sgn p q

lemma sgn_mul_self (p : V × Fin 3) (w : V × Fin 3 → Bool) : sgn p w * sgn p w = 1 := by
  rw [← abs_mul_abs_self, abs_sgn]; norm_num

omit [IsProbabilityMeasure μ] in
/-- Integrals of sums and differences, with integrability carried along. -/
lemma int_add {f g : (V × Fin 3 → Bool) → ℝ} {a b : ℝ} (hf : Integrable f μ ∧ ∫ w, f w ∂μ = a)
    (hg : Integrable g μ ∧ ∫ w, g w ∂μ = b) :
    Integrable (fun w => f w + g w) μ ∧ ∫ w, f w + g w ∂μ = a + b :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

omit [IsProbabilityMeasure μ] in
lemma int_sub {f g : (V × Fin 3 → Bool) → ℝ} {a b : ℝ} (hf : Integrable f μ ∧ ∫ w, f w ∂μ = a)
    (hg : Integrable g μ ∧ ∫ w, g w ∂μ = b) :
    Integrable (fun w => f w - g w) μ ∧ ∫ w, f w - g w ∂μ = a - b :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

lemma int_X_mul (u v : V) : Integrable (fun w => X u w * X v w) μ := by
  simp only [X, Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => int_mul _ _

lemma X_sq (h : SightSym (seesC G) μ) (v : V) : ∫ w, X v w * X v w ∂μ = 3 := by
  simp only [X, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => int_mul _ _]
  have (i : Fin 3) : ∫ w, ∑ j, sgn (v, i) w * sgn (v, j) w ∂μ = 1 := by
    rw [integral_finsetSum _ fun _ _ => int_mul _ _, Finset.sum_eq_single i]
    · simp [sgn_mul_self]
    · intro j _ hj
      exact pair_zero h (fun e => hj (Prod.ext_iff.1 e).2.symm) fun e => e.1 rfl
    · simp
  simp [this]

variable [Fintype V]

/-- The mean square of the total falls short of `3 |V|^2` by the spread of the vertex sums. -/
lemma total (h : SightSym (seesC G) μ) :
    2 * ∫ w, (∑ p, sgn p w) ^ 2 ∂μ + ∑ u : V, ∑ v : V, ∫ w, (X u w - X v w) ^ 2 ∂μ
      = 6 * (Fintype.card V : ℝ) ^ 2 := by
  have e1 : ∫ w, (∑ p, sgn p w) ^ 2 ∂μ = ∑ u : V, ∑ v : V, ∫ w, X u w * X v w ∂μ := by
    have (w : V × Fin 3 → Bool) : (∑ p, sgn p w) ^ 2 = ∑ u : V, ∑ v : V, X u w * X v w := by
      rw [← Finset.sum_mul_sum, ← sq, Fintype.sum_prod_type]; rfl
    simp_rw [this]
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => int_X_mul _ _]
    exact Finset.sum_congr rfl fun _ _ => integral_finsetSum _ fun _ _ => int_X_mul _ _
  have e2 (u v : V) : ∫ w, (X u w - X v w) ^ 2 ∂μ = 6 - 2 * ∫ w, X u w * X v w ∂μ := by
    have (w : V × Fin 3 → Bool) : (X u w - X v w) ^ 2 =
        X u w * X u w + X v w * X v w - 2 * (X u w * X v w) := by ring
    simp_rw [this]
    rw [(int_sub (int_add ⟨int_X_mul u u, X_sq h u⟩ ⟨int_X_mul v v, X_sq h v⟩)
      ⟨(int_X_mul u v).const_mul 2, integral_const_mul _ _⟩).2]
    ring
  simp_rw [e1, e2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem law_le (h : SightSym (seesC G) μ) :
    ∫ w, (∑ p, sgn p w) ^ 2 ∂μ ≤ 3 * (Fintype.card V : ℝ) ^ 2 := by
  have h0 : 0 ≤ ∑ u : V, ∑ v : V, ∫ w, (X u w - X v w) ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  linarith [total h]

/-- From a law attaining the bound to a colouring: almost every outcome whose vertex sums are not
`3` or `-3` is one. -/
theorem colourable_of_law (h : SightSym (seesC G) μ)
    (he : ∫ w, (∑ p, sgn p w) ^ 2 ∂μ = 3 * (Fintype.card V : ℝ) ^ 2) : G.Colorable 3 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨SimpleGraph.Coloring.mk (fun v => hV.elim v) fun {v} => hV.elim v⟩
  have iS (u v : V) : Integrable (fun w => (X u w - X v w) ^ 2) μ := by
    have (w : V × Fin 3 → Bool) : (X u w - X v w) ^ 2 =
        X u w * X u w + X v w * X v w - 2 * (X u w * X v w) := by ring
    simp_rw [this]
    exact ((int_X_mul u u).add (int_X_mul v v)).sub ((int_X_mul u v).const_mul _)
  -- all vertex sums agree
  have hX : ∀ᵐ w ∂μ, ∀ u v : V, X u w = X v w := by
    rw [ae_all_iff]; intro u; rw [ae_all_iff]; intro v
    have h0 : ∑ u : V, ∑ v : V, ∫ w, (X u w - X v w) ^ 2 ∂μ = 0 := by linarith [total h]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      integral_nonneg fun w => sq_nonneg (X u w - X v w)).1 h0 u (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
      integral_nonneg fun w => sq_nonneg (X u w - X v w)).1 h1 v (Finset.mem_univ _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _) (iS u v)).1 h2] with w hw
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hw)
  have hXi (v : V) (w : V × Fin 3 → Bool) : X v w = ((∑ k, sg (w (v, k)) : ℤ) : ℝ) := by
    simp [X, sgn_eq]
  -- adjacent vertices never clash
  have hR : ∀ᵐ w ∂μ, ∀ u v : V, G.Adj u v → ∀ k,
      R (fun j => w (u, j)) (fun j => w (v, j)) k = 0 := by
    rw [ae_all_iff]; intro u; rw [ae_all_iff]; intro v
    by_cases huv : G.Adj u v
    swap
    · exact ae_of_all _ fun _ h => absurd h huv
    have key : ∀ᵐ w ∂μ, ∀ k, R (fun j => w (u, j)) (fun j => w (v, j)) k = 0 := by
      rw [ae_all_iff]; intro k
      have z1 : ∀ x : V, ∀ i j : Fin 3, i ≠ j → ∫ w, sgn (x, i) w * sgn (x, j) w ∂μ = 0 :=
        fun x i j hij => pair_zero h (fun e => hij (Prod.ext_iff.1 e).2) fun e => e.1 rfl
      have z2 : ∫ w, sgn (u, k) w * sgn (v, k) w ∂μ = 0 :=
        pair_zero h (fun e => huv.ne (Prod.ext_iff.1 e).1) fun e => e.2 ⟨rfl, huv⟩
      have n1 : k + 1 ≠ k + 2 := by clear z2; revert k; decide
      have n2 : k ≠ k + 1 := by clear z2; revert k; decide
      have n3 : k ≠ k + 2 := by clear z2; revert k; decide
      let F : (V × Fin 3 → Bool) → ℝ := fun w =>
        2 * (sgn (u, k) w * sgn (v, k) w) + sgn (u, k + 1) w * sgn (u, k + 2) w
          + sgn (v, k + 1) w * sgn (v, k + 2) w
          - sgn (u, k) w * sgn (u, k + 1) w - sgn (u, k) w * sgn (u, k + 2) w
          - sgn (v, k) w * sgn (v, k + 1) w - sgn (v, k) w * sgn (v, k + 2) w
      have hF (w : V × Fin 3 → Bool) :
          F w = (R (fun j => w (u, j)) (fun j => w (v, j)) k : ℝ) := by
        simp only [F, R, sgn_eq]; push_cast; ring
      have m (p q : V × Fin 3) (hz : ∫ w, sgn p w * sgn q w ∂μ = 0) :
          Integrable (fun w => sgn p w * sgn q w) μ ∧ ∫ w, sgn p w * sgn q w ∂μ = 0 :=
        ⟨int_mul p q, hz⟩
      have d : Integrable (fun w => 2 * (sgn (u, k) w * sgn (v, k) w)) μ ∧
          ∫ w, 2 * (sgn (u, k) w * sgn (v, k) w) ∂μ = 0 :=
        ⟨(int_mul _ _).const_mul 2, by rw [integral_const_mul, z2, mul_zero]⟩
      have all := int_sub (int_sub (int_sub (int_sub (int_add (int_add d (m _ _ (z1 u _ _ n1)))
        (m _ _ (z1 v _ _ n1))) (m _ _ (z1 u _ _ n2))) (m _ _ (z1 u _ _ n3))) (m _ _ (z1 v _ _ n2)))
        (m _ _ (z1 v _ _ n3))
      have iF : Integrable F μ := all.1
      have eF : ∫ w, F w ∂μ = 0 := all.2.trans (by norm_num)
      have F0 : 0 ≤ᵐ[μ] F := by
        filter_upwards [hX] with w hw
        have := hw u v
        rw [hXi, hXi] at this
        have := (R_spec (fun j => w (u, j)) (fun j => w (v, j)) (by exact_mod_cast this) k).1
        change (0 : ℝ) ≤ F w
        rw [hF]; exact_mod_cast this
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae F0 iF).1 eF] with w hw
      have : F w = 0 := hw
      rw [hF] at this; exact_mod_cast this
    filter_upwards [key] with w hw _ using hw
  -- an outcome with small vertex sums
  obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, (∀ u v : V, X u w = X v w) ∧ (∀ u v : V, G.Adj u v → ∀ k,
      R (fun j => w (u, j)) (fun j => w (v, j)) k = 0) ∧ X v₀ w * X v₀ w < 9 := by
    by_contra hc
    push Not at hc
    have : ∀ᵐ w ∂μ, (9 : ℝ) ≤ X v₀ w * X v₀ w := by
      filter_upwards [hX, hR] with w h1 h2 using hc w h1 h2
    have := integral_mono_ae (integrable_const _) (int_X_mul (μ := μ) v₀ v₀) this
    rw [X_sq h] at this
    norm_num at this
  have odd (v : V) : ∃ k, w (v, k) ≠ w (v, k + 1) ∧ w (v, k) ≠ w (v, k + 2) := by
    refine exists_odd (fun k => w (v, k)) ?_
    rw [hw1 v₀ v, hXi, ← sq] at hw3
    exact_mod_cast hw3
  choose c hc using odd
  refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv e => ?_⟩
  have e1 := hw1 u v
  rw [hXi, hXi] at e1
  have := (R_spec (fun j => w (u, j)) (fun j => w (v, j)) (by exact_mod_cast e1) (c u)).2
    ⟨(hc u).1, (hc u).2, e ▸ (hc v).1, e ▸ (hc v).2⟩
  rw [hw2 u v huv] at this
  exact lt_irrefl _ this

end Law

variable [Fintype V] (G : SimpleGraph V)

/-- **Upper bound.** In every measurable no-signalling model the mean square is at most `3 |V|^2`. -/
theorem meanSquare_le_three (κ : Kernel (V × Fin 3 → Bool) (V × Fin 3 → Bool)) [IsMarkovKernel κ]
    (hκ : NoSig (seesC G) κ) : meanSquare κ Finset.univ ≤ 3 * (Fintype.card V : ℝ) ^ 2 := by
  rw [meanSquare_eq]; exact law_le (winLaw_sightSym κ hκ.flip)

/-- From a colouring to a model: players of one colour win or lose together, and the three colours
are independent fair coins. -/
theorem exists_model_of_colourable (h : G.Colorable 3) :
    ∃ κ : Kernel (V × Fin 3 → Bool) (V × Fin 3 → Bool), IsMarkovKernel κ ∧ NoSig (seesC G) κ ∧
      meanSquare κ Finset.univ = 3 * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨c⟩ := h
  let b : V × Fin 3 → Fin 3 := fun p => c p.1 + p.2
  have hB : ∀ p q, p ≠ q → b p = b q → seesC G p q := by
    rintro ⟨u, i⟩ ⟨v, j⟩ hne e
    refine ⟨fun huv => ?_, fun ⟨hij, ha⟩ => ?_⟩
    · obtain rfl : u = v := huv
      exact hne (by rw [add_left_cancel (show c u + i = c u + j from e)])
    · obtain rfl : i = j := hij
      exact c.valid ha (add_right_cancel (show c u + i = c v + i from e))
  obtain ⟨κ, hm, hκ, hw⟩ := (win_laws_exactly (seesC G) (R4.H4.Blocks.coinLaw b)).2 (R4.H4.Blocks.coinLaw_sightSym hB)
  refine ⟨κ, hm, hκ, ?_⟩
  rw [meanSquare_eq, hw, R4.H4.Blocks.coinLaw, integral_map (R4.H4.Blocks.measurable_lift b).aemeasurable
    ((Finset.measurable_fun_sum _ fun i _ => measurable_sgn i).pow_const 2).aestronglyMeasurable]
  have e (x : Fin 3 → Bool) : (∑ p : V × Fin 3, sgn p fun v => x (b v)) ^ 2 =
      (Fintype.card V : ℝ) ^ 2 * ∑ i, ∑ j, sgn i x * sgn j x := by
    have : ∑ p : V × Fin 3, (sgn p fun v => x (b v)) = (Fintype.card V : ℝ) * ∑ i, sgn i x := by
      rw [Fintype.sum_prod_type]
      have (v : V) : ∑ k : Fin 3, (sgn (v, k) fun q => x (b q)) = ∑ i, sgn i x :=
        Fintype.sum_equiv (Equiv.addLeft (c v)) _ _ fun k => rfl
      simp [this]
    rw [this, mul_pow, ← Finset.sum_mul_sum, sq (∑ i, sgn i x)]
  simp_rw [e]
  have hi (i j : Fin 3) : Integrable (fun x => sgn i x * sgn j x) (hats (Fin 3)) :=
    integrable_mul_sign measurable_sgn abs_sgn i j
  rw [integral_const_mul, integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
  have hs : SightSym (fun _ _ : Fin 3 => False) (hats (Fin 3)) := by
    intro F i _ _; rw [hats_map_flip1]
  have (i : Fin 3) : ∫ x, ∑ j, sgn i x * sgn j x ∂hats (Fin 3) = 1 := by
    rw [integral_finsetSum _ fun _ _ => hi _ _, Finset.sum_eq_single i]
    · have (x : Fin 3 → Bool) : sgn i x * sgn i x = 1 := by
        rw [← abs_mul_abs_self, abs_sgn]; norm_num
      simp [this]
    · intro j _ hj
      exact sgn_orthogonal (fun _ h => h) hs hj.symm fun h => h.1
    · simp
  simp [this]; ring

/-- **The extremal mean square encodes 3-colourability.** Some measurable no-signalling model has
mean square `3 |V|^2` iff `G` has a proper colouring with 3 colours. -/
theorem attains_iff_colourable :
    (∃ κ : Kernel (V × Fin 3 → Bool) (V × Fin 3 → Bool), IsMarkovKernel κ ∧ NoSig (seesC G) κ ∧
      meanSquare κ Finset.univ = 3 * (Fintype.card V : ℝ) ^ 2) ↔ G.Colorable 3 := by
  refine ⟨?_, exists_model_of_colourable G⟩
  rintro ⟨κ, _, hκ, h⟩
  rw [meanSquare_eq] at h
  exact colourable_of_law (winLaw_sightSym κ hκ.flip) h

end R6.H6.Colour

#print axioms R6.H6.Colour.meanSquare_le_three
#print axioms R6.H6.Colour.attains_iff_colourable
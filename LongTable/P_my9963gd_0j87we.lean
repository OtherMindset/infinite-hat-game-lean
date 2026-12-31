import LongTable.P_my98x91o_biz2is

/-!
The largest entry sum `gramMax` of a sight pattern compared with the trace-one version `theta`
(the Lovász theta function of the complement of the mutual-sight graph):
`theta² ≤ gramMax ≤ |A| theta`.
-/

open Matrix
open scoped ENNReal Classical MatrixOrder

namespace R3.H3L.Theta

open R3.H3

variable {V : Type*}

/-- Positive semidefinite, trace one, zero at distinct players who do not both see each other. -/
structure IsThetaFeasible (sees : V → V → Prop) (A : Finset V) (M : Matrix A A ℝ) : Prop where
  psd : M.PosSemidef
  trace_one : ∑ i, M i i = 1
  zero : ∀ i j : A, i ≠ j → ¬ (sees i j ∧ sees j i) → M i j = 0

noncomputable def theta (sees : V → V → Prop) (A : Finset V) : ℝ :=
  sSup {r | ∃ M : Matrix A A ℝ, IsThetaFeasible sees A M ∧ r = ∑ i, ∑ j, M i j}

lemma gramMax_nonneg (sees : V → V → Prop) (A : Finset V) : 0 ≤ gramMax sees A := by
  have h1 : IsSightGram sees A 1 :=
    ⟨Matrix.PosSemidef.one, fun i => by simp, fun i j hij _ => by simp [hij]⟩
  have h : (A.card : ℝ) ≤ gramMax sees A := by
    refine le_csSup (gram_bddAbove sees A) ⟨1, h1, ?_⟩
    simp [Matrix.one_apply]
  exact le_trans (Nat.cast_nonneg _) h

/-- Each feasible trace-one pattern with entry sum `s` gives a unit-diagonal pattern with entry sum
at least `s²`. -/
lemma sq_le_gramMax {sees : V → V → Prop} {A : Finset V} {M : Matrix A A ℝ}
    (hM : IsThetaFeasible sees A M) : (∑ i, ∑ j, M i j) ^ 2 ≤ gramMax sees A := by
  obtain ⟨vec, hvec⟩ := exists_vectors hM.psd
  set w : A → EuclideanSpace ℝ A := fun i => vec i with hw
  set s := ∑ i, ∑ j, M i j with hs
  set z := ∑ i, w i with hz
  have hz2 : ‖z‖ ^ 2 = s := by
    rw [← real_inner_self_eq_norm_sq, hz, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => hvec i j
  have hs0 : 0 ≤ s := by rw [← hz2]; positivity
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using gramMax_nonneg sees A
  have hzn : 0 < ‖z‖ := by
    refine (norm_nonneg z).lt_of_ne fun h => ?_
    rw [← h] at hz2
    simp at hz2
    linarith
  set e : EuclideanSpace ℝ A := ‖z‖⁻¹ • z with he
  have hen : ‖e‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hzn)
  set u : A → EuclideanSpace ℝ A := fun i => ‖w i‖⁻¹ • w i with hu
  have hwu : ∀ i, w i = ‖w i‖ • u i := by
    intro i
    by_cases h : w i = 0
    · simp [hu, h]
    · rw [hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  have hu1 : ∀ i, ‖u i‖ ≤ 1 := by
    intro i
    by_cases h : w i = 0
    · simp [hu, h]
    · exact (norm_smul_inv_norm (𝕜 := ℝ) h).le
  set p : A → ℝ := fun i => inner ℝ (u i) e with hp
  have hp1 : ∀ i, |p i| ≤ 1 := fun i =>
    (abs_real_inner_le_norm _ _).trans (by rw [hen, mul_one]; exact hu1 i)
  have htr : ∑ i, ‖w i‖ ^ 2 = 1 := by
    rw [← hM.trace_one]
    exact Finset.sum_congr rfl fun i _ => by rw [← real_inner_self_eq_norm_sq]; exact hvec i i
  have hsum : ∑ i, ‖w i‖ * p i = ‖z‖ := by
    have h1 : inner ℝ z e = ‖z‖ := by
      rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [← h1, hz, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [hwu i, real_inner_smul_left]
  have hsp : s ≤ ∑ i, p i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w i‖) p
    rw [hsum, hz2, htr, one_mul] at this
    exact this
  set ε : A → ℝ := fun i => if 0 ≤ p i then 1 else -1 with hε
  have hε2 : ∀ i, ε i * ε i = 1 := fun i => by simp only [hε]; split_ifs <;> norm_num
  set y := ∑ i, ε i • u i with hy
  have hy1 : s ≤ inner ℝ y e := by
    rw [hy, sum_inner]
    refine hsp.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [real_inner_smul_left]
    change p i ^ 2 ≤ ε i * p i
    have h1 : ε i * p i = |p i| := by
      simp only [hε]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
    rw [h1, ← sq_abs]
    nlinarith [abs_nonneg (p i), hp1 i]
  have hy2 : s ^ 2 ≤ ‖y‖ ^ 2 := by
    refine pow_le_pow_left₀ hs0 (hy1.trans ?_) 2
    exact (real_inner_le_norm _ _).trans (by rw [hen, mul_one])
  -- the unit-diagonal pattern: signed Gram matrix of the `u i`, filled up on the diagonal
  set G : Matrix A A ℝ := Matrix.gram ℝ (fun i => ε i • u i) with hG
  set D : Matrix A A ℝ := Matrix.diagonal (fun i => 1 - ‖u i‖ ^ 2) with hD
  have hGapp : ∀ i j, G i j = ε i * ε j * inner ℝ (u i) (u j) := by
    intro i j
    rw [hG, Matrix.gram_apply, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hDpsd : D.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => ?_
    have := pow_le_one₀ (n := 2) (norm_nonneg (u i)) (hu1 i)
    simpa using this
  have hN : IsSightGram sees A (G + D) := by
    refine ⟨(Matrix.posSemidef_gram ℝ _).add hDpsd, fun i => ?_, fun i j hij hn => ?_⟩
    · rw [Matrix.add_apply, hGapp, hε2, one_mul, real_inner_self_eq_norm_sq, hD,
        Matrix.diagonal_apply_eq]
      ring
    · have h0 : inner ℝ (w i) (w j) = 0 := by
        rw [hw]
        exact (hvec i j).trans (hM.zero i j hij hn)
      have h1 : inner ℝ (u i) (u j) = 0 := by
        rw [hu]
        simp only [real_inner_smul_left, real_inner_smul_right, h0, mul_zero]
      rw [Matrix.add_apply, hGapp, h1, hD, Matrix.diagonal_apply_ne _ hij]
      ring
  have hGsum : ∑ i, ∑ j, G i j = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hy, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    rfl
  have hDsum : 0 ≤ ∑ i, ∑ j, D i j := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    by_cases h : i = j
    · subst h
      rw [hD, Matrix.diagonal_apply_eq]
      have := pow_le_one₀ (n := 2) (norm_nonneg (u i)) (hu1 i)
      linarith
    · rw [hD, Matrix.diagonal_apply_ne _ h]
  refine le_trans ?_ (le_csSup (gram_bddAbove sees A) ⟨G + D, hN, rfl⟩)
  have : ∑ i, ∑ j, (G + D) i j = ∑ i, ∑ j, G i j + ∑ i, ∑ j, D i j := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
  rw [this, hGsum]
  linarith

/-- **`theta² ≤ gramMax`.** -/
theorem theta_sq_le_gramMax (sees : V → V → Prop) (A : Finset V) :
    theta sees A ^ 2 ≤ gramMax sees A := by
  have h0 := gramMax_nonneg sees A
  have hle : theta sees A ≤ √(gramMax sees A) := by
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro r ⟨M, hM, rfl⟩
    exact Real.le_sqrt_of_sq_le (sq_le_gramMax hM)
  have hnn : 0 ≤ theta sees A := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨M, hM, rfl⟩
    have := hM.psd.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
    simpa [dotProduct, Matrix.mulVec] using this
  have := pow_le_pow_left₀ hnn hle 2
  rwa [Real.sq_sqrt h0] at this

/-- **`gramMax ≤ |A| theta`.** -/
theorem gramMax_le_card_mul_theta (sees : V → V → Prop) (A : Finset V) :
    gramMax sees A ≤ A.card * theta sees A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have : gramMax sees (∅ : Finset V) ≤ 0 := by
      refine Real.sSup_le ?_ le_rfl
      rintro r ⟨M, -, rfl⟩
      simp
    simpa using this
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have bdd : BddAbove {r | ∃ M : Matrix A A ℝ, IsThetaFeasible sees A M ∧ r = ∑ i, ∑ j, M i j} := by
    refine ⟨√(gramMax sees A), ?_⟩
    rintro r ⟨M, hM, rfl⟩
    exact Real.le_sqrt_of_sq_le (sq_le_gramMax hM)
  have key : ∀ M : Matrix A A ℝ, IsSightGram sees A M →
      ∑ i, ∑ j, M i j ≤ A.card * theta sees A := by
    intro M hM
    have hN : IsThetaFeasible sees A ((A.card : ℝ)⁻¹ • M) := by
      refine ⟨hM.psd.smul (inv_nonneg.2 hc.le), ?_, fun i j hij hn => ?_⟩
      · simp [Matrix.smul_apply, hM.diag, mul_inv_cancel₀ hc.ne']
      · simp [Matrix.smul_apply, hM.zero i j hij hn]
    have h := le_csSup bdd ⟨_, hN, rfl⟩
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    rw [inv_mul_le_iff₀ hc] at h
    exact h
  have hnn : 0 ≤ (A.card : ℝ) * theta sees A := by
    have h1 : IsSightGram sees A 1 :=
      ⟨Matrix.PosSemidef.one, fun i => by simp, fun i j hij _ => by simp [hij]⟩
    refine le_trans ?_ (key 1 h1)
    simp [Matrix.one_apply]
  refine Real.sSup_le ?_ hnn
  rintro r ⟨M, hM, rfl⟩
  exact key M hM

end R3.H3L.Theta

#print axioms R3.H3L.Theta.theta_sq_le_gramMax
#print axioms R3.H3L.Theta.gramMax_le_card_mul_theta
import LongTable.P_mya3pgak_jyi9c8
import LongTable.P_mya3iv3m_42kbdh

/-!
# Reader's form: the mean square of the score reaches `3 |V|^2` exactly for 3-colourable graphs

The statements use only finite sums, and every definition they rest on is written out here. The
imports are needed for the proofs only: the theorem on kernels is `R6.H6.Colour` (#mya3iv3m-42kbdh)
and the passage from tables to kernels is from `R6.H6L.AllWinPlain` (#mya3pgak-jyi9c8).

Players are `V × Fin 3`, each with one two-coloured hat; hats are independent fair coins. A table
`q` gives for each colouring `x` the probability `q x g` of the joint guess `g`. A player scores `1`
if its guess is its own hat and `-1` otherwise.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace R6.H6L.MSPlain

variable {V : Type*}

/-- `sees G p q`: player `p` sees the hat of player `q`. -/
def sees (G : SimpleGraph V) (p q : V × Fin 3) : Prop :=
  p.1 ≠ q.1 ∧ ¬ (p.2 = q.2 ∧ G.Adj p.1 q.1)

section Tables

variable {P : Type*} [Fintype P] (s : P → P → Prop)

/-- A probability table of joint guesses that satisfies no-signalling: the chance that the players
of `F` guess as in `g` depends only on the hats that some member of `F` sees. -/
def IsNoSig (q : (P → Bool) → (P → Bool) → ℝ) : Prop :=
  (∀ x g, 0 ≤ q x g) ∧ (∀ x, ∑ g, q x g = 1) ∧
    ∀ (F : Finset P) (x y : P → Bool), (∀ j ∈ F, ∀ i, s j i → x i = y i) → ∀ g : P → Bool,
      (∑ h ∈ Finset.univ.filter (fun h => ∀ j ∈ F, h j = g j), q x h)
        = ∑ h ∈ Finset.univ.filter (fun h => ∀ j ∈ F, h j = g j), q y h

/-- The mean, over the colouring and the guesses, of the square of the total score. -/
noncomputable def meanSq (q : (P → Bool) → (P → Bool) → ℝ) : ℝ :=
  (∑ x, ∑ g, q x g * (∑ p, if g p = x p then (1:ℝ) else -1) ^ 2) / 2 ^ Fintype.card P

lemma isNoSig_iff (q : (P → Bool) → (P → Bool) → ℝ) :
    IsNoSig s q ↔ R6.H6L.AllWinPlain.IsNoSig s q := Iff.rfl

lemma meanSq_eq (κ : Kernel (P → Bool) (P → Bool)) [IsMarkovKernel κ]
    (q : (P → Bool) → (P → Bool) → ℝ) (hq : ∀ x g, (κ x).real {g} = q x g) :
    R3.H3.meanSquare κ Finset.univ = meanSq q := by
  have hs : ∀ x : P → Bool, (R3.H3.hats P).real {x} = 1 / 2 ^ Fintype.card P := fun x => by
    have e : ({x} : Set (P → Bool)) = R3.H3.pat Finset.univ x := by
      ext w; simp [R3.H3.pat, funext_iff]
    rw [measureReal_def, e, R3.H3.hats_pat, ENNReal.toReal_pow, Finset.card_univ]
    simp
  unfold R3.H3.meanSquare R3.H3.play meanSq
  rw [Measure.integral_compProd Integrable.of_finite, integral_fintype Integrable.of_finite,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_fintype Integrable.of_finite, hs, smul_eq_mul, one_div, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hq, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [R3.H3.sgn, R3.H3.wins]

end Tables

variable [Fintype V] (G : SimpleGraph V)

lemma sees_eq : sees G = R6.H6.Colour.seesC G := rfl

lemma bridge (q : (V × Fin 3 → Bool) → (V × Fin 3 → Bool) → ℝ) (h : IsNoSig (sees G) q) :
    ∃ κ : Kernel (V × Fin 3 → Bool) (V × Fin 3 → Bool), IsMarkovKernel κ ∧
      R3.H3.NoSig (sees G) κ ∧ R3.H3.meanSquare κ Finset.univ = meanSq q := by
  obtain ⟨h0, h1, h2⟩ := h
  have := R6.H6L.AllWinPlain.toKernel_markov q h0 h1
  have hq := R6.H6L.AllWinPlain.toKernel_real q h0
  refine ⟨R6.H6L.AllWinPlain.toKernel q, this,
    (R6.H6L.AllWinPlain.noSig_iff (sees G) _ q hq).2 h2, meanSq_eq _ q fun x g => ?_⟩
  have := hq x {g}
  simpa using this

/-- **Bound.** In every no-signalling table the mean square is at most `3 |V|^2`. -/
theorem meanSq_le (q : (V × Fin 3 → Bool) → (V × Fin 3 → Bool) → ℝ) (h : IsNoSig (sees G) q) :
    meanSq q ≤ 3 * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨κ, _, hκ, e⟩ := bridge G q h
  rw [← e]
  exact R6.H6.Colour.meanSquare_le_three G κ hκ

/-- **The bound is reached iff the graph is 3-colourable.** -/
theorem meanSq_attains_iff_colorable :
    (∃ q : (V × Fin 3 → Bool) → (V × Fin 3 → Bool) → ℝ,
      IsNoSig (sees G) q ∧ meanSq q = 3 * (Fintype.card V : ℝ) ^ 2) ↔ G.Colorable 3 := by
  rw [← R6.H6.Colour.attains_iff_colourable G]
  constructor
  · rintro ⟨q, h, hv⟩
    obtain ⟨κ, hm, hκ, e⟩ := bridge G q h
    exact ⟨κ, hm, hκ, e.trans hv⟩
  · rintro ⟨κ, _, h, hv⟩
    have hr : ∀ x (S : Finset (V × Fin 3 → Bool)),
        (κ x).real (↑S) = ∑ g ∈ S, (κ x).real {g} := fun x S =>
      (sum_measureReal_singleton S).symm
    refine ⟨fun x g => (κ x).real {g}, ⟨fun _ _ => measureReal_nonneg, fun x => ?_,
      (R6.H6L.AllWinPlain.noSig_iff (sees G) κ _ hr).1 h⟩,
      (meanSq_eq κ _ fun _ _ => rfl).symm.trans hv⟩
    have h := hr x Finset.univ
    rw [Finset.coe_univ, probReal_univ] at h
    convert h.symm

end R6.H6L.MSPlain

#print axioms R6.H6L.MSPlain.meanSq_le
#print axioms R6.H6L.MSPlain.meanSq_attains_iff_colorable
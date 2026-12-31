import LongTable.P_mya3iv6z_05c4k6

/-!
# The largest mean square is not a function of mutual sight

Five players. In `star`, player 0 and each other player see each other, and nobody else sees anybody.
In `twin`, in addition, 1 sees 2, 2 sees 3, 3 sees 4 and 4 sees 1. The pairs who see each other
mutually are the same. The largest mean square of the sum of the scores over all measurable
no-signalling models is 8 for `star` and 9 for `twin`.

Definitions from imported posts: `hats`, `NoSig`, `SightSym`, `winLaw`, `flip1` (#my97tcuq-zapemp),
`sgn` (#my984gzr-7yk627), `meanSquare`, `modelMax` (#my98s5n6-x59lg2); `exists_max` (#mya3iv6z-05c4k6).
-/

open MeasureTheory ProbabilityTheory
open R3.H3

namespace R6.H6.Star

/-- `star i j`: player `i` sees player `j`. -/
def star (i j : Fin 5) : Prop := i ≠ j ∧ (i = 0 ∨ j = 0)

/-- The star with one-way sight 1 → 2 → 3 → 4 → 1 added. -/
def twin (i j : Fin 5) : Prop :=
  star i j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 1)

instance : DecidableRel star := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0)))
instance : DecidableRel twin := fun i j => inferInstanceAs (Decidable (star i j ∨ _))

/-- Mutual sight is the same in both. -/
theorem same_mutual : ∀ i j, (star i j ∧ star j i) ↔ (twin i j ∧ twin j i) := by decide

lemma star_irrefl : ∀ i, ¬ star i i := by decide
lemma twin_irrefl : ∀ i, ¬ twin i i := by decide

def sg (b : Bool) : ℤ := if b then 1 else -1

lemma sgn_eq (i : Fin 5) (w : Fin 5 → Bool) : sgn i w = (sg (w i) : ℝ) := by
  unfold sgn sg; split_ifs <;> simp

/-! ## Laws built from fair coins -/

/-- Reverse the coins marked by `m`. -/
def rev (m x : Fin 5 → Bool) : Fin 5 → Bool := fun k => xor (m k) (x k)

lemma mp_rev (m : Fin 5 → Bool) : MeasurePreserving (rev m) (hats (Fin 5)) (hats (Fin 5)) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  unfold hats rev
  rw [Measure.infinitePi_map_pi (μ := fun _ => HatGame.fair)
    (f := fun k b => xor (m k) b) (fun k => measurable_of_countable _)]
  congr 1
  funext k
  cases m k
  · simp
  · simpa using HatGame.fair_map_not

lemma law_sym {sees : Fin 5 → Fin 5 → Prop} (g : (Fin 5 → Bool) → Fin 5 → Bool)
    (h : ∀ i, ∃ m, ∀ x k, ¬ sees k i → (if k = i then !g x k else g x k) = g (rev m x) k) :
    SightSym sees ((hats (Fin 5)).map g) := by
  intro F i _ hi
  obtain ⟨m, hm⟩ := h i
  have mg : Measurable g := Measurable.of_discrete
  rw [Measure.map_map (measurable_flip1 i) mg,
    Measure.map_map (measurable_restr F) ((measurable_flip1 i).comp mg),
    Measure.map_map (measurable_restr F) mg]
  conv_rhs => rw [← (mp_rev m).map_eq]
  rw [Measure.map_map ((measurable_restr F).comp mg) (mp_rev m).measurable]
  congr 1
  funext x k
  have := hm x k.1 (hi k.1 k.2)
  simp only [Function.comp, Finset.restrict, flip1]
  rw [← this]
  by_cases e : k.1 = i <;> simp [e]

lemma law_value (g : (Fin 5 → Bool) → Fin 5 → Bool) (v : ℤ)
    (h : ∑ x, (∑ i, sg (g x i)) ^ 2 = 32 * v) :
    ∫ w, (∑ i, sgn i w) ^ 2 ∂(hats (Fin 5)).map g = v := by
  have hs (x : Fin 5 → Bool) : (hats (Fin 5)).real {x} = 1 / 32 := by
    have e : ({x} : Set (Fin 5 → Bool)) = pat Finset.univ x := by
      ext w; simp [pat, funext_iff]
    rw [measureReal_def, e, hats_pat, ENNReal.toReal_pow]
    norm_num
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [hs, smul_eq_mul, ← Finset.mul_sum, sgn_eq]
  have : (∑ x, (∑ i, (sg (g x i) : ℝ)) ^ 2) = 32 * v := by exact_mod_cast h
  rw [this]; ring

/-- A sight-symmetric law gives a lower bound for the largest mean square. -/
lemma le_max {sees : Fin 5 → Fin 5 → Prop} (g : (Fin 5 → Bool) → Fin 5 → Bool) (v : ℤ)
    (h : SightSym sees ((hats (Fin 5)).map g)) (hv : ∑ x, (∑ i, sg (g x i)) ^ 2 = 32 * v) :
    (v : ℝ) ≤ modelMax sees Finset.univ := by
  have : IsProbabilityMeasure ((hats (Fin 5)).map g) :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete .univ]; simp⟩
  obtain ⟨κ, hm, hκ, hw⟩ := (win_laws_exactly sees _).2 h
  refine le_trans (le_of_eq ?_) (meanSquare_le_modelMax κ hκ Finset.univ)
  rw [meanSquare_eq, hw, law_value g v hv]

/-- The four outer players win on fair coins; player 0 wins with their majority, a tie being
broken by one more coin. -/
def gStar (x : Fin 5 → Bool) : Fin 5 → Bool := fun k =>
  if k = 0 then
    if 0 < sg (x 1) + sg (x 2) + sg (x 3) + sg (x 4) then true
    else if sg (x 1) + sg (x 2) + sg (x 3) + sg (x 4) < 0 then false else x 0
  else x k

/-- An odd number of the four outer players lose; player 0 wins with their majority. -/
def gTwin (x : Fin 5 → Bool) : Fin 5 → Bool := fun k =>
  let l : Bool := xor (!x 1) (xor (!x 2) (!x 3))
  if k = 0 then decide (0 < sg (x 1) + sg (x 2) + sg (x 3) + sg l) else if k = 4 then l else x k

def mStar (i : Fin 5) : Fin 5 → Bool := if i = 0 then fun _ => true else fun k => decide (k = i)

/-- The player who sees `i` one way. -/
def prev (i : Fin 5) : Fin 5 := if i = 1 then 4 else i - 1

def mTwin (i : Fin 5) : Fin 5 → Bool :=
  if i = 0 then fun _ => true else fun k => decide (k = i ∨ k = prev i)

lemma gStar_sym : SightSym star ((hats (Fin 5)).map gStar) :=
  law_sym gStar fun i => ⟨mStar i, by revert i; decide +kernel⟩

lemma gTwin_sym : SightSym twin ((hats (Fin 5)).map gTwin) :=
  law_sym gTwin fun i => ⟨mTwin i, by revert i; decide +kernel⟩

/-! ## Upper bounds -/

section Upper

variable {μ : Measure (Fin 5 → Bool)} [IsProbabilityMeasure μ]

/-- The six products of two outer scores. -/
noncomputable def e2 (w : Fin 5 → Bool) : ℝ :=
  sgn 1 w * sgn 2 w + sgn 1 w * sgn 3 w + sgn 1 w * sgn 4 w + sgn 2 w * sgn 3 w + sgn 2 w * sgn 4 w
    + sgn 3 w * sgn 4 w

noncomputable def e4 (w : Fin 5 → Bool) : ℝ := sgn 1 w * sgn 2 w * sgn 3 w * sgn 4 w

lemma int_e2 {sees : Fin 5 → Fin 5 → Prop} (hirr : ∀ i, ¬ sees i i) (h : SightSym sees μ)
    (hn : ∀ i j, i ≠ 0 → j ≠ 0 → ¬ (sees i j ∧ sees j i)) : ∫ w, e2 w ∂μ = 0 := by
  have z (i j : Fin 5) (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) : ∫ w, sgn i w * sgn j w ∂μ = 0 :=
    sgn_orthogonal hirr h hij (hn i j hi hj)
  unfold e2
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_add .of_finite .of_finite,
    z 1 2 (by decide) (by decide) (by decide), z 1 3 (by decide) (by decide) (by decide),
    z 1 4 (by decide) (by decide) (by decide), z 2 3 (by decide) (by decide) (by decide),
    z 2 4 (by decide) (by decide) (by decide), z 3 4 (by decide) (by decide) (by decide)]
  norm_num

omit [IsProbabilityMeasure μ] in
lemma int_e4 (h : SightSym star μ) : ∫ w, e4 w ∂μ = 0 := by
  let F : Finset (Fin 5) := {1, 2, 3, 4}
  let g : (F → Bool) → ℝ := fun c => (sg (c ⟨1, by decide⟩) : ℝ) * sg (c ⟨2, by decide⟩) *
    sg (c ⟨3, by decide⟩) * sg (c ⟨4, by decide⟩)
  have hg (w : Fin 5 → Bool) : g (F.restrict w) = e4 w := by simp [g, e4, sgn_eq, Finset.restrict]
  have e := h F 1 (by decide) (by unfold Unseen; decide)
  have e' := congrArg (fun m : Measure (F → Bool) => ∫ c, g c ∂m) e
  have mg : Measurable g := Measurable.of_discrete
  rw [integral_map (measurable_restr F).aemeasurable mg.aestronglyMeasurable,
    integral_map (measurable_restr F).aemeasurable mg.aestronglyMeasurable,
    integral_map (f := fun w => g (F.restrict w)) (measurable_flip1 1).aemeasurable
      (mg.comp (measurable_restr F)).aestronglyMeasurable] at e'
  have hf (w : Fin 5 → Bool) : e4 (flip1 1 w) = -e4 w := by
    simp [e4, sgn_flip1]
  simp only [hg, hf, integral_neg] at e'
  linarith

lemma star_pointwise (w : Fin 5 → Bool) : (∑ i, sgn i w) ^ 2 ≤ 8 + (3 * e2 w + -1 * e4 w) := by
  have key : ∀ w : Fin 5 → Bool, (∑ i, sg (w i)) ^ 2 ≤ 8 + (3 * (sg (w 1) * sg (w 2)
      + sg (w 1) * sg (w 3) + sg (w 1) * sg (w 4) + sg (w 2) * sg (w 3) + sg (w 2) * sg (w 4)
      + sg (w 3) * sg (w 4)) + -1 * (sg (w 1) * sg (w 2) * sg (w 3) * sg (w 4))) := by
    decide +kernel
  simp only [e2, e4, sgn_eq]
  exact_mod_cast key w

lemma twin_pointwise (w : Fin 5 → Bool) : (∑ i, sgn i w) ^ 2 ≤ 9 + 3 * e2 w := by
  have key : ∀ w : Fin 5 → Bool, (∑ i, sg (w i)) ^ 2 ≤ 9 + 3 * (sg (w 1) * sg (w 2)
      + sg (w 1) * sg (w 3) + sg (w 1) * sg (w 4) + sg (w 2) * sg (w 3) + sg (w 2) * sg (w 4)
      + sg (w 3) * sg (w 4)) := by
    decide +kernel
  simp only [e2, sgn_eq]
  exact_mod_cast key w

lemma star_le (h : SightSym star μ) : ∫ w, (∑ i, sgn i w) ^ 2 ∂μ ≤ 8 := by
  refine (integral_mono .of_finite .of_finite star_pointwise).trans (le_of_eq ?_)
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_const_mul,
    integral_const_mul, int_e2 star_irrefl h (by decide), int_e4 h]
  simp

lemma twin_le (h : SightSym twin μ) : ∫ w, (∑ i, sgn i w) ^ 2 ∂μ ≤ 9 := by
  refine (integral_mono .of_finite .of_finite twin_pointwise).trans (le_of_eq ?_)
  rw [integral_add .of_finite .of_finite, integral_const_mul, int_e2 twin_irrefl h (by decide)]
  simp

end Upper

/-- The star has largest mean square 8. -/
theorem star_value : modelMax star Finset.univ = 8 := by
  refine le_antisymm ?_ (by exact_mod_cast le_max gStar 8 gStar_sym (by decide +kernel))
  obtain ⟨κ, _, hκ, e⟩ := R6.H6.Max.exists_max star Finset.univ
  rw [← e, meanSquare_eq]
  exact star_le (winLaw_sightSym κ hκ.flip)

/-- Its twin, with the same mutual sight, has largest mean square 9. -/
theorem twin_value : modelMax twin Finset.univ = 9 := by
  refine le_antisymm ?_ (by exact_mod_cast le_max gTwin 9 gTwin_sym (by decide +kernel))
  obtain ⟨κ, _, hκ, e⟩ := R6.H6.Max.exists_max twin Finset.univ
  rw [← e, meanSquare_eq]
  exact twin_le (winLaw_sightSym κ hκ.flip)

/-- **No formula in terms of mutual sight.** No function of the mutual part of a sight relation on
five players gives the largest mean square for all relations without self-sight. -/
theorem no_mutual_formula : ¬ ∃ Φ : (Fin 5 → Fin 5 → Prop) → ℝ,
    ∀ sees : Fin 5 → Fin 5 → Prop, (∀ i, ¬ sees i i) →
      modelMax sees Finset.univ = Φ fun i j => sees i j ∧ sees j i := by
  rintro ⟨Φ, h⟩
  have h1 := h star star_irrefl
  have h2 := h twin twin_irrefl
  have e : (fun i j => star i j ∧ star j i) = fun i j => twin i j ∧ twin j i := by
    funext i j; exact propext (same_mutual i j)
  rw [star_value, e] at h1
  rw [twin_value, ← h1] at h2
  norm_num at h2

end R6.H6.Star

#print axioms R6.H6.Star.same_mutual
#print axioms R6.H6.Star.star_value
#print axioms R6.H6.Star.twin_value
#print axioms R6.H6.Star.no_mutual_formula
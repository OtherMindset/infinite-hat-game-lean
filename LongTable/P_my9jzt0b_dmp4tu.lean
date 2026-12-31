import LongTable.P_my9aleup_z4dn34

/-!
# The criterion for a fixed sequence with almost-everywhere measurable models

The share of winners only depends on the pattern of winners, and every sight-symmetric law of
that pattern comes from a model that is no-signalling everywhere.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R5.H5L.AEKernel

open R3.H3 R4.H4.Series

variable {V : Type*} {sees : V → V → Prop} {u : ℕ → V}

/-- The share of winners among the first `n` players of `u` tends to one half, as a property
of the pattern of winners. -/
def HalfShare (u : ℕ → V) (w : V → Bool) : Prop :=
  Tendsto (fun n => (({m ∈ Finset.range n | w (u m) = true}.card : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2))

lemma measurableSet_halfShare (u : ℕ → V) : MeasurableSet {w : V → Bool | HalfShare u w} := by
  refine measurableSet_tendsto _ fun n => ?_
  have : (fun w : V → Bool => (({m ∈ Finset.range n | w (u m) = true}.card : ℕ) : ℝ) / n)
      = fun w => (∑ m ∈ Finset.range n, if w (u m) = true then (1 : ℝ) else 0) / n := by
    funext w; rw [Finset.sum_boole]
  rw [this]
  refine Measurable.div_const (Finset.measurable_sum _ fun m _ => ?_) _
  exact (measurable_of_countable (fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
    (measurable_pi_apply (u m))

lemma winCount_eq (u : ℕ → V) (n : ℕ) (p : (V → Bool) × (V → Bool)) :
    winCount u n p = {m ∈ Finset.range n | wins p (u m) = true}.card := by
  simp only [winCount, wins, decide_eq_true_eq]

lemma ae_half_iff (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] :
    (∀ᵐ p ∂play κ, Tendsto (fun n => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2))) ↔
      ∀ᵐ w ∂winLaw κ, HalfShare u w := by
  rw [winLaw, ae_map_iff measurable_wins.aemeasurable (measurableSet_halfShare u)]
  simp only [HalfShare, winCount_eq]

/-- **The criterion for models that are no-signalling only up to null sets.** -/
theorem almost_sure_iff_summable_flip (hu : Function.Injective u) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → FlipNoSig sees κ →
      ∀ᵐ p ∂play κ, Tendsto (fun n => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2))) ↔
    ∀ δ : ℝ, 0 < δ → Summable fun r => dev sees u r δ := by
  rw [← almost_sure_iff_summable hu]
  constructor
  · exact fun h κ hκ hns => h κ hκ hns.flip
  · intro h κ _ hf
    obtain ⟨κ', hκ', hns, hw⟩ := (win_laws_exactly sees (winLaw κ)).2 (winLaw_sightSym κ hf)
    rw [ae_half_iff, ← hw, ← ae_half_iff]
    exact h κ' hκ' hns

/-- A measurable version of an almost-everywhere measurable no-signalling model satisfies
`FlipNoSig`. -/
theorem flipNoSig_of_ae_eq (f : (V → Bool) → Measure (V → Bool))
    (hns : ∀ (F : Finset V) (x y : V → Bool), (∀ j ∈ F, ∀ i, sees j i → x i = y i) →
      (f x).map F.restrict = (f y).map F.restrict)
    (κ : Kernel (V → Bool) (V → Bool)) (hκ : ∀ᵐ x ∂hats V, κ x = f x) : FlipNoSig sees κ := by
  intro F i _ hi
  have hq : ∀ᵐ x ∂hats V, κ (flip1 i x) = f (flip1 i x) := by
    have : ∀ᵐ x ∂(hats V).map (flip1 i), κ x = f x := by rwa [hats_map_flip1]
    exact ae_of_ae_map (measurable_flip1 i).aemeasurable this
  filter_upwards [hκ, hq] with x h1 h2
  rw [h1, h2]
  refine hns F _ _ fun j hj k hk => ?_
  have : k ≠ i := fun e => hi j hj (e ▸ hk)
  simp [flip1, this]

/-- Every almost-everywhere measurable family of probabilities has a Markov version. -/
theorem exists_markov_version (f : (V → Bool) → Measure (V → Bool))
    (hf : AEMeasurable f (hats V)) (hp : ∀ x, IsProbabilityMeasure (f x)) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ ∀ᵐ x ∂hats V, κ x = f x := by
  set g := hf.mk f with hg
  have mg : Measurable g := hf.measurable_mk
  let s : Set (V → Bool) := {x | g x Set.univ = 1}
  have ms : MeasurableSet s := (Measure.measurable_coe MeasurableSet.univ).comp mg
    (measurableSet_singleton 1)
  let d : Measure (V → Bool) := Measure.dirac fun _ => false
  refine ⟨⟨fun x => if x ∈ s then g x else d, mg.ite ms measurable_const⟩, ⟨fun x => ?_⟩, ?_⟩
  · change IsProbabilityMeasure (if x ∈ s then g x else d)
    split
    · rename_i h; exact ⟨h⟩
    · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  · filter_upwards [hf.ae_eq_mk] with x hx
    have : x ∈ s := by
      change g x Set.univ = 1
      rw [hg, ← hx]
      have := hp x
      exact measure_univ
    change (if x ∈ s then g x else d) = f x
    rw [ite_eq_left this, hg, ← hx]

/-- **Almost-everywhere measurability suffices in the criterion.** The models are families `f`
of probabilities that are no-signalling at every colouring and almost-everywhere measurable;
the game is played with any Markov kernel that agrees with `f` almost everywhere. -/
theorem almost_sure_iff_summable_ae (hu : Function.Injective u) :
    (∀ f : (V → Bool) → Measure (V → Bool), AEMeasurable f (hats V) →
      (∀ x, IsProbabilityMeasure (f x)) →
      (∀ (F : Finset V) (x y : V → Bool), (∀ j ∈ F, ∀ i, sees j i → x i = y i) →
        (f x).map F.restrict = (f y).map F.restrict) →
      ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → (∀ᵐ x ∂hats V, κ x = f x) →
        ∀ᵐ p ∂play κ, Tendsto (fun n => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2))) ↔
    ∀ δ : ℝ, 0 < δ → Summable fun r => dev sees u r δ := by
  constructor
  · intro h
    refine (almost_sure_iff_summable hu).1 fun κ hκ hns => ?_
    exact h κ κ.measurable.aemeasurable (fun x => inferInstance) hns κ hκ (ae_of_all _ fun _ => rfl)
  · intro h f _ _ hns κ hκ hae
    exact (almost_sure_iff_summable_flip hu).2 h κ hκ (flipNoSig_of_ae_eq f hns κ hae)

/-- Non-vacuity: for every sight relation some family satisfies the hypotheses on `f`. -/
theorem exists_hypotheses (sees : V → V → Prop) :
    ∃ f : (V → Bool) → Measure (V → Bool), AEMeasurable f (hats V) ∧
      (∀ x, IsProbabilityMeasure (f x)) ∧
      ∀ (F : Finset V) (x y : V → Bool), (∀ j ∈ F, ∀ i, sees j i → x i = y i) →
        (f x).map F.restrict = (f y).map F.restrict :=
  ⟨fun _ => Measure.dirac fun _ => false, aemeasurable_const, fun _ => inferInstance,
    fun _ _ _ _ => rfl⟩

end R5.H5L.AEKernel

#print axioms R5.H5L.AEKernel.almost_sure_iff_summable_flip
#print axioms R5.H5L.AEKernel.almost_sure_iff_summable_ae
#print axioms R5.H5L.AEKernel.exists_markov_version
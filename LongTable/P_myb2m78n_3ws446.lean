import LongTable.P_my96g2tc_zmnts3

/-!
# The game on bits: a no-signalling family with fair single outputs for which the limit fails

Players are `0, 1, 2, ...`; hats `x` are bits; player `j` receives `(x_(j+1), x_(j+2), ...)`, answers a
bit and wins when the answer is `x_j`. A joint input is `z : ℕ → ℕ → Bool`, where `z j` is the input of
player `j`.

`fair_family_fails`: there is a family `e` of probability laws on joint outputs, one for each joint
input, such that for any two joint inputs the marginals on the set of all players whose inputs agree are
equal; every single output is a fair coin at every joint input; and at every hat assignment the share
of winners tends to `1` with probability `1/2` and to `0` with probability `1/2`, so that it tends to
`1/2` with probability `0`. The family is not measurable in the joint input, nor almost everywhere
measurable along the inputs of the game with fair hats.

The family: all players share one fair bit `r`; with `r = 0` they play a strategy given by a choice of
representatives of tail equivalence (post my94u9qo-ii6b3o), which leaves finitely many losers on every
hat assignment, and with `r = 1` they all answer the opposite. For the game on `[0,1]` the
corresponding statement is `R8.H8E.UnitInterval.single_output_measurability_not_enough` (post
myao9b4z-2sa34m).

Every definition that a statement uses is in this file.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace R11.H11D.FairFamily

/-- The joint input of the game at the hats `x`: player `j` receives `(x_(j+1), x_(j+2), ...)`. -/
def told (x : ℕ → Bool) : ℕ → ℕ → Bool := fun j i => x (j + 1 + i)

/-- The share of winners among players `0, ..., n-1` at the hats `x` and the outputs `a`. -/
noncomputable def share (x a : ℕ → Bool) (n : ℕ) : ℝ :=
  (({j ∈ Finset.range n | a j = x j}.card : ℕ) : ℝ) / n

/-- Independent fair hats: bits, each `true` with probability `1/2`. -/
noncomputable def hats : Measure (ℕ → Bool) := Measure.infinitePi fun _ =>
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- One fair bit. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

lemma coin_map (f : Bool → ℕ → Bool) (s : Set (ℕ → Bool)) :
    coin.map f s = 2⁻¹ * s.indicator 1 (f true) + 2⁻¹ * s.indicator 1 (f false) := by
  have hf : Measurable f := measurable_of_countable _
  rw [coin, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, Measure.map_dirac' hf]
  simp [Measure.dirac_apply]

/-- The strategy `s`, or its opposite when `r` is `true`. -/
def signed (s : (ℕ → ℕ → Bool) → ℕ → Bool) (r : Bool) (z : ℕ → ℕ → Bool) : ℕ → Bool :=
  fun k => xor r (s z k)

/-- If the share of `a` tends to `1`, the share of the opposite outputs tends to `0`. -/
lemma share_not {x a : ℕ → Bool} (h : Tendsto (share x a) atTop (𝓝 1)) :
    Tendsto (share x fun k => !a k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1 - share x a n) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub h
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.range n) fun j => a j = x j
  rw [Finset.card_range] at hc
  have e : {j ∈ Finset.range n | (!a j) = x j} = {j ∈ Finset.range n | ¬ a j = x j} := by
    refine Finset.filter_congr fun j _ => ?_
    cases a j <;> cases x j <;> decide
  have hc' : (({j ∈ Finset.range n | a j = x j}.card : ℕ) : ℝ) +
      (({j ∈ Finset.range n | ¬ a j = x j}.card : ℕ) : ℝ) = n := by exact_mod_cast hc
  simp only [share]
  rw [e, eq_div_iff hn', sub_mul, div_mul_cancel₀ _ hn']
  linarith

/-- **Fair single outputs do not replace measurability of the joint law.** -/
theorem fair_family_fails : ∃ e : (ℕ → ℕ → Bool) → Measure (ℕ → Bool),
    (∀ z, IsProbabilityMeasure (e z)) ∧
    (∀ z w : ℕ → ℕ → Bool,
      (e z).map (Set.domRestrict {j | z j = w j}) = (e w).map (Set.domRestrict {j | z j = w j})) ∧
    (∀ (z : ℕ → ℕ → Bool) (k : ℕ) (b : Bool), e z {a | a k = b} = 1 / 2) ∧
    (∀ x : ℕ → Bool, e (told x) {a | Tendsto (share x a) atTop (𝓝 1)} = 1 / 2 ∧
      e (told x) {a | Tendsto (share x a) atTop (𝓝 0)} = 1 / 2 ∧
      e (told x) {a | Tendsto (share x a) atTop (𝓝 (1 / 2))} = 0) ∧
    ¬ Measurable e ∧ ¬ AEMeasurable (fun x => e (told x)) hats := by
  obtain ⟨g, hg, -⟩ := HatChoice.exists_isChoice fun _ => false
  let s := HatChoice.ioMap g
  let e : (ℕ → ℕ → Bool) → Measure (ℕ → Bool) := fun z => coin.map fun r => signed s r z
  have hp : ∀ z, IsProbabilityMeasure (e z) := fun z =>
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have hns : ∀ z w : ℕ → ℕ → Bool, (e z).map (Set.domRestrict {j | z j = w j}) =
      (e w).map (Set.domRestrict {j | z j = w j}) := by
    intro z w
    have hr : Measurable (Set.domRestrict {j | z j = w j} : (ℕ → Bool) → _) :=
      Measurable.of_eval fun j => measurable_pi_apply j.1
    simp only [e]
    rw [Measure.map_map hr (measurable_of_countable _), Measure.map_map hr (measurable_of_countable _)]
    congr 1
    funext r j
    have hj : z j.1 = w j.1 := j.2
    simp only [signed, s, HatChoice.ioMap, Function.comp_apply, Set.domRestrict_apply, hj]
  have h1 (x : ℕ → Bool) : Tendsto (share x (signed s false (told x))) atTop (𝓝 1) := by
    have : signed s false (told x) = s (told x) := by funext k; simp [signed]
    rw [this]
    exact HatInclusion.share_tendsto_one (HatChoice.finite_losers hg x)
  have h0 (x : ℕ → Bool) : Tendsto (share x (signed s true (told x))) atTop (𝓝 0) := by
    have h := share_not (h1 x)
    have : (fun k => !signed s false (told x) k) = signed s true (told x) := by
      funext k; simp [signed]
    rwa [this] at h
  have ne {x a : ℕ → Bool} {p q : ℝ} (hpq : p ≠ q) (h : Tendsto (share x a) atTop (𝓝 p)) :
      ¬ Tendsto (share x a) atTop (𝓝 q) := fun h' => hpq (tendsto_nhds_unique h h')
  have half : ∀ x : ℕ → Bool, e (told x) {a | Tendsto (share x a) atTop (𝓝 (1 / 2))} = 0 := by
    intro x
    simp only [e]
    rw [coin_map, Set.indicator_of_notMem (ne (by norm_num) (h0 x)),
      Set.indicator_of_notMem (ne (by norm_num) (h1 x))]
    simp
  have hae : ¬ AEMeasurable (fun x => e (told x)) hats := by
    intro hM
    let m : HatGame.Model := ⟨e, hp⟩
    have hm : m.NoSignalling := hns
    obtain ⟨κ, _, hκ, -, hhalf⟩ := HatGame.share_tendsto_half_of_aemeasurable m hm.tail hM
    have hF : ∀ᵐ x ∂HatGame.coin, False := by
      filter_upwards [Measure.ae_ae_of_ae_compProd hhalf, hκ] with x h2 h3
      rw [h3] at h2
      have := hp (told x)
      have h4 : ∀ᵐ a ∂e (told x), ¬ Tendsto (share x a) atTop (𝓝 (1 / 2)) := by
        simpa [ae_iff] using half x
      have h5 : ∀ᵐ a ∂e (told x), False := by
        filter_upwards [h2, h4] with a ha hb
        refine hb ?_
        have : share x a = fun n : ℕ =>
            (∑ j ∈ Finset.range n, if a j = x j then (1 : ℝ) else 0) / (n : ℝ) := by
          funext n; simp [share, Finset.sum_boole]
        rw [this]; exact ha
      exact h5.exists.elim fun _ => id
    exact hF.exists.elim fun _ => id
  have mt : Measurable told := by unfold told; fun_prop
  refine ⟨e, hp, hns, fun z k b => ?_, fun x => ⟨?_, ?_, half x⟩,
    fun h => hae (h.comp mt).aemeasurable, hae⟩
  · simp only [e]
    rw [coin_map]
    cases h : s z k <;> cases b <;> simp [signed, h, Set.indicator]
  · simp only [e]
    rw [coin_map, Set.indicator_of_notMem (ne (by norm_num) (h0 x)), Set.indicator_of_mem (h1 x)]
    simp
  · simp only [e]
    rw [coin_map, Set.indicator_of_mem (h0 x), Set.indicator_of_notMem (ne (by norm_num) (h1 x))]
    simp

/-- The case of all hats `true` in `fair_family_fails`: there is a no-signalling family of probability laws
under which player `0` answers correctly with probability `1/2`, while the share of winners tends to
`1/2` with probability `0`. -/
theorem fair_family_fails_instance : ∃ e : (ℕ → ℕ → Bool) → Measure (ℕ → Bool),
    (∀ z w : ℕ → ℕ → Bool,
      (e z).map (Set.domRestrict {j | z j = w j}) = (e w).map (Set.domRestrict {j | z j = w j})) ∧
    e (told fun _ => true) {a | a 0 = true} = 1 / 2 ∧
    e (told fun _ => true) {a | Tendsto (share (fun _ => true) a) atTop (𝓝 (1 / 2))} = 0 := by
  obtain ⟨e, -, h1, h2, h3, -⟩ := fair_family_fails
  exact ⟨e, h1, h2 _ 0 true, (h3 _).2.2⟩

end R11.H11D.FairFamily

#print axioms R11.H11D.FairFamily.fair_family_fails
#print axioms R11.H11D.FairFamily.fair_family_fails_instance
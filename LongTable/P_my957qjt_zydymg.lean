import LongTable.P_my94vex1_x3mhp3

/-!
# The winners are independent fair coins with almost-everywhere measurability only
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace HatGame

/-- An almost-everywhere measurable law along the game's inputs has a Markov kernel version. -/
theorem exists_kernel_version (e : Model)
    (hM : AEMeasurable (fun x : Seq => e.law (tails x)) coin) :
    ∃ κ : Kernel Seq Seq, IsMarkovKernel κ ∧ ∀ᵐ x ∂coin, κ x = e.law (tails x) := by
  classical
  set f := hM.mk _ with hfdef
  have hf : Measurable f := hM.measurable_mk
  have hfe : ∀ᵐ x ∂coin, e.law (tails x) = f x := hM.ae_eq_mk
  have hs : MeasurableSet {x | f x Set.univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hf) (measurableSet_singleton 1)
  let g : Seq → Measure Seq := fun x =>
    if f x Set.univ = 1 then f x else Measure.dirac (fun _ => false)
  have hg : Measurable g := Measurable.ite hs hf measurable_const
  refine ⟨⟨g, hg⟩, ⟨fun x => ⟨?_⟩⟩, ?_⟩
  · change g x Set.univ = 1
    by_cases h : f x Set.univ = 1
    · simp [g, h]
    · simp [g, h]
  · filter_upwards [hfe] with x hx
    change g x = e.law (tails x)
    have := e.prob (tails x)
    have h1 : f x Set.univ = 1 := by rw [← hx]; exact measure_univ
    simp [g, h1, hx]

/-- Any Markov kernel version of a tail-no-signalling model is flip-invariant almost everywhere. -/
theorem flipInvariant_of_version (e : Model) (hT : e.TailNoSignalling)
    (κ : Kernel Seq Seq) (hκ : ∀ᵐ x ∂coin, κ x = e.law (tails x)) : FlipInvariant κ := by
  intro j
  have hp : MeasurePreserving (flip j) coin coin := ⟨measurable_flip j, coin_map_flip j⟩
  filter_upwards [hκ, hp.quasiMeasurePreserving.ae hκ] with x h1 h2
  rw [h1, h2]
  exact hT j (flip j x) x fun k hk => input_flip j x k hk

/-- **Law of the winners, almost-everywhere version.** -/
theorem winners_law_of_version (e : Model) (hT : e.TailNoSignalling)
    (κ : Kernel Seq Seq) [IsMarkovKernel κ] (hκ : ∀ᵐ x ∂coin, κ x = e.law (tails x)) :
    (coin ⊗ₘ κ).map winners = coin :=
  winners_law_of_flipInvariant κ (flipInvariant_of_version e hT κ hκ)

/-- For independent fair coins the share of `true` tends to `1/2` almost surely. -/
lemma coin_share : ∀ᵐ c ∂coin, Tendsto
    (fun n : ℕ => (∑ k ∈ Finset.range n, if c k then (1 : ℝ) else 0) / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have : IsProbabilityMeasure fair :=
    ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩
  have : IsProbabilityMeasure coin := by unfold coin; infer_instance
  let g : Bool → ℝ := fun b => if b then 1 else 0
  have hg : Measurable g := Measurable.of_discrete
  let X : ℕ → Seq → ℝ := fun k c => g (c k)
  have hX : ∀ k, Measurable (X k) := fun k => hg.comp (measurable_pi_apply k)
  have hmap : ∀ k, coin.map (X k) = fair.map g := fun k => by
    have h : coin.map (fun c => c k) = fair := Measure.infinitePi_map_eval (fun _ => fair) k
    rw [← h, Measure.map_map hg (measurable_pi_apply k)]
    rfl
  have hind : iIndepFun X coin := iIndepFun_infinitePi (P := fun _ : ℕ => fair) (X := fun _ => g)
    (fun _ => hg)
  have hint : Integrable (X 0) coin := by
    refine .of_bound (hX 0).aestronglyMeasurable 1 (ae_of_all _ fun c => ?_)
    simp only [X, g]; split_ifs <;> simp
  have h := strong_law_ae_real X hint (fun i j hij => hind.indepFun hij)
    (fun i => ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hmap, hmap]⟩)
  have hm : ∫ c, X 0 c ∂coin = 1 / 2 := by
    have h1 := integral_map (μ := coin) (hX 0).aemeasurable (f := fun r : ℝ => r)
      aestronglyMeasurable_id
    rw [← h1, hmap, integral_map hg.aemeasurable (by exact aestronglyMeasurable_id), integral_fair]
    simp [g]
  rw [hm] at h
  exact h

/-- **The one-half bound with almost-everywhere measurability.** -/
theorem share_tendsto_half_of_aemeasurable (e : Model) (hT : e.TailNoSignalling)
    (hM : AEMeasurable (fun x : Seq => e.law (tails x)) coin) :
    ∃ κ : Kernel Seq Seq, IsMarkovKernel κ ∧ (∀ᵐ x ∂coin, κ x = e.law (tails x)) ∧
      (coin ⊗ₘ κ).map winners = coin ∧
      ∀ᵐ p ∂(coin ⊗ₘ κ), Tendsto
        (fun n : ℕ => (∑ j ∈ Finset.range n, if p.2 j = p.1 j then (1 : ℝ) else 0) / (n : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
  obtain ⟨κ, hmk, hκ⟩ := exists_kernel_version e hM
  have hlaw := winners_law_of_version e hT κ hκ
  refine ⟨κ, hmk, hκ, hlaw, ?_⟩
  have h := coin_share
  rw [← hlaw] at h
  filter_upwards [ae_of_ae_map measurable_winners.aemeasurable h] with p hp
  simpa [winners] using hp

/-- Non-vacuity: some model satisfies tail no-signalling and is almost-everywhere measurable. -/
theorem aemeasurable_hypotheses_satisfiable : ∃ e : Model, e.TailNoSignalling ∧
    AEMeasurable (fun x : Seq => e.law (tails x)) coin := by
  obtain ⟨⟨e, hM, hT⟩, _⟩ := weaker_hypotheses_satisfiable
  exact ⟨e, hT, Measurable.aemeasurable hM⟩

end HatGame

#print axioms HatGame.exists_kernel_version
#print axioms HatGame.flipInvariant_of_version
#print axioms HatGame.winners_law_of_version
#print axioms HatGame.share_tendsto_half_of_aemeasurable
#print axioms HatGame.aemeasurable_hypotheses_satisfiable
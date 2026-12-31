import LongTable.P_my950fyx_3p65ao
import LongTable.P_my94u9qo_ii6b3o
import LongTable.P_my957qjt_zydymg

/-!
# Two notions of probabilistic strategy, and what separates them

* a family of probability measures indexed by the joint input, nothing asked of the dependence
  on the input (arXiv:2604.20756v2, Defs. 2.1-2.3);
* a Markov kernel (the same, measurable in the joint input).

Part 1 is the Comment's point (i), its Thms 2.5 and 2.6, for any Bell scenario.
Part 2 specialises it to the hat game, in the definitions of `HatGame` and `HatBridge`.
Part 3 is the separation, by the axiom-of-choice strategy of `HatChoice`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace Bell

variable {J I O : Type*} [MeasurableSpace O]

/-- An empirical model over the Bell scenario with parties `J`, inputs `I`, outcomes `O`. -/
structure Empirical (J I O : Type*) [MeasurableSpace O] where
  law : (J → I) → Measure (J → O)
  prob : ∀ x, IsProbabilityMeasure (law x)

/-- Eq. (2.1) of the Comment. -/
def Empirical.NoSignalling (e : Empirical J I O) : Prop :=
  ∀ x y : J → I, (e.law x).map (Set.domRestrict {j | x j = y j}) =
    (e.law y).map (Set.domRestrict {j | x j = y j})

/-- The functional no-signalling principle: output `j` depends on input `j` only. -/
def FunctionalNS (f : (J → I) → J → O) : Prop := ∀ j x y, x j = y j → f x j = f y j

/-- The model induced by a function: the point mass at its value. -/
noncomputable def det (f : (J → I) → J → O) : Empirical J I O where
  law x := Measure.dirac (f x)
  prob _ := inferInstance

theorem measurable_graph (x : J → I) : Measurable fun (h : J × I → O) (j : J) => h (j, x j) :=
  Measurable.of_eval fun j => measurable_pi_apply (j, x j)

theorem measurable_domRestrict (U : Set J) : Measurable (Set.domRestrict U : (J → O) → U → O) :=
  Measurable.of_eval fun j => measurable_pi_apply j.1

/-- The local model of a probability measure on assignments `J × I → O`. -/
noncomputable def ofLocal (μ : Measure (J × I → O)) [IsProbabilityMeasure μ] : Empirical J I O where
  law x := μ.map fun h j => h (j, x j)
  prob x := ⟨by rw [Measure.map_apply (measurable_graph x) MeasurableSet.univ]; simp⟩

/-- Thm 2.5 of the Comment: local models are no-signalling. -/
theorem ofLocal_noSignalling (μ : Measure (J × I → O)) [IsProbabilityMeasure μ] :
    (ofLocal μ).NoSignalling := by
  intro x y
  simp only [ofLocal]
  rw [Measure.map_map (measurable_domRestrict _) (measurable_graph x),
    Measure.map_map (measurable_domRestrict _) (measurable_graph y)]
  congr 1
  funext h j
  exact congrArg (fun i => h (j.1, i)) j.2

/-- The function on (party, input) pairs that a functionally no-signalling map determines. -/
def hat (f : (J → I) → J → O) : J × I → O := fun p => f (fun _ => p.2) p.1

/-- The model of a functionally no-signalling map is local, given by one point mass. -/
theorem det_eq_ofLocal {f : (J → I) → J → O} (hf : FunctionalNS f) :
    det f = ofLocal (Measure.dirac (hat f)) := by
  unfold det ofLocal
  congr 1
  funext x
  rw [Measure.map_dirac' (measurable_graph x)]
  congr 1
  funext j
  exact hf j x (fun _ => x j) rfl

/-- **Point (i), Thm 2.6 of the Comment**, for any parties, inputs and outcome space, with no
measurability assumption on `f`. -/
theorem det_noSignalling {f : (J → I) → J → O} (hf : FunctionalNS f) : (det f).NoSignalling :=
  det_eq_ofLocal hf ▸ ofLocal_noSignalling _

end Bell

namespace HatInclusion

open HatGame Bell

/-- An empirical model over the hat game's scenario, as a `HatGame.Model`. -/
def ofBell (e : Empirical ℕ Seq Bool) : Model := ⟨e.law, e.prob⟩

theorem ofBell_noSignalling (e : Empirical ℕ Seq Bool) :
    (ofBell e).NoSignalling ↔ e.NoSignalling := Iff.rfl

/-- The deterministic strategy of an input-output map, as a family of point masses. -/
noncomputable def detModel (f : (ℕ → Seq) → Seq) : Model := ofBell (det f)

/-- **Kernel ⇒ family.** The families that come from a Markov kernel are the measurable ones,
and the two readings of no-signalling agree on them. -/
theorem kernel_iff_measurable (e : Model) : Measurable e.law ↔
    ∃ (κ : Kernel (ℕ → Seq) Seq) (_ : IsMarkovKernel κ), HatBridge.toModel κ = e ∧
      (HatClaimB.MultiPartyNS κ ↔ e.NoSignalling) := by
  constructor
  · intro h
    exact ⟨⟨e.law, h⟩, ⟨e.prob⟩, rfl, Iff.rfl⟩
  · rintro ⟨κ, _, rfl, -⟩
    exact κ.measurable

/-- **Point (i) for the hat game, with its converse.** The point-mass family of `f` is
no-signalling exactly when `f` is functionally no-signalling, measurable or not. -/
theorem detModel_noSignalling_iff (f : (ℕ → Seq) → Seq) :
    (detModel f).NoSignalling ↔ FunctionalNS f := by
  refine ⟨fun h j x y hj => ?_, fun h => det_noSignalling h⟩
  have h1 := h x y
  simp only [detModel, ofBell, det, Measure.map_dirac' (measurable_domRestrict _)] at h1
  exact congrFun (dirac_eq_dirac_iff.1 h1) ⟨j, hj⟩

/-- A deterministic strategy is a Markov kernel exactly when its map is measurable. -/
theorem detModel_measurable_iff (f : (ℕ → Seq) → Seq) :
    Measurable (detModel f).law ↔ Measurable f :=
  ⟨fun h => HatChoice.measurable_of_measurable_dirac h, fun h => Measure.measurable_dirac.comp h⟩

/-- No-signalling is a real condition: it fails when every player outputs a bit of player 1's
input. -/
theorem signalling_example : ¬ (detModel fun u _ => u 1 0).NoSignalling := by
  rw [detModel_noSignalling_iff]
  intro h
  have := h 0 (fun _ _ => false) (fun j _ => decide (j = 1)) (by simp)
  simp at this

/-- If all but finitely many players win, the share of winners tends to `1`. -/
theorem share_tendsto_one {x a : Seq} (h : {k | a k ≠ x k}.Finite) :
    Tendsto (fun n : ℕ => (numWinners n (x, a) : ℝ) / n) atTop (𝓝 1) := by
  have hlow (n : ℕ) : (n : ℝ) - h.toFinset.card ≤ numWinners n (x, a) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range n) fun j => a j = x j
    have h2 : (Finset.filter (fun j => ¬ a j = x j) (Finset.range n)).card ≤ h.toFinset.card :=
      Finset.card_le_card fun j hj => by simpa using (Finset.mem_filter.1 hj).2
    have h3 : n ≤ numWinners n (x, a) + h.toFinset.card := by
      rw [Finset.card_range] at h1
      change n ≤ (Finset.filter (fun j => a j = x j) (Finset.range n)).card + _
      omega
    have : (n : ℝ) ≤ numWinners n (x, a) + h.toFinset.card := by exact_mod_cast h3
    linarith
  have hup (n : ℕ) : (numWinners n (x, a) : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le
  have hl : Tendsto (fun n : ℕ => (1 : ℝ) - h.toFinset.card / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (h.toFinset.card : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', one_mul]
    exact hlow n
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    exact hup n

/-- Under `e`, on every hat assignment, almost surely all but finitely many players win. -/
def CofinitelyWinning (e : Model) : Prop :=
  ∀ x : Seq, ∀ᵐ a ∂e.law (tails x), {k | a k ≠ x k}.Finite

/-- For such a model the share of winners tends to `1` almost surely, on every hat assignment. -/
theorem CofinitelyWinning.share {e : Model} (h : CofinitelyWinning e) (x : Seq) :
    ∀ᵐ a ∂e.law (tails x), Tendsto (fun n : ℕ => (numWinners n (x, a) : ℝ) / n) atTop (𝓝 1) := by
  filter_upwards [h x] with a ha using share_tendsto_one ha

/-- For such a model the event "share of winners → 1/2" has probability `0`, on every hat
assignment. -/
theorem CofinitelyWinning.not_half {e : Model} (h : CofinitelyWinning e) (x : Seq) :
    e.law (tails x) {a | Tendsto (fun n : ℕ => (numWinners n (x, a) : ℝ) / n) atTop (𝓝 (1 / 2))}
      = 0 := by
  have h1 : ∀ᵐ a ∂e.law (tails x),
      ¬ Tendsto (fun n : ℕ => (numWinners n (x, a) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    filter_upwards [h.share x] with a ha hb
    have := tendsto_nhds_unique ha hb
    norm_num at this
  rw [ae_iff] at h1
  simpa using h1

/-- **Winning forces non-measurability, without a Vitali argument.** A family with no-signalling
for tail sets under which almost surely all but finitely many players win is not
almost-everywhere measurable along the game's inputs. So it is no kernel, and agrees with no
kernel on almost every hat assignment. -/
theorem CofinitelyWinning.not_aemeasurable {e : Model} (h : CofinitelyWinning e)
    (hT : e.TailNoSignalling) : ¬ AEMeasurable (fun x : Seq => e.law (tails x)) coin := by
  intro hM
  obtain ⟨κ, _, hκ, -, hhalf⟩ := share_tendsto_half_of_aemeasurable e hT hM
  have hF : ∀ᵐ x ∂coin, False := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hhalf, hκ] with x h1 h2
    rw [h2] at h1
    have := e.prob (tails x)
    have h3 : ∀ᵐ a ∂e.law (tails x), False := by
      filter_upwards [h1, h.share x] with a ha hb
      have hb' : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, if a j = x j then (1 : ℝ) else 0) / n)
          atTop (𝓝 1) := by simpa [numWinners, Finset.sum_boole] using hb
      have := tendsto_nhds_unique ha hb'
      norm_num at this
    exact h3.exists.elim fun _ => id
  exact hF.exists.elim fun _ => id

theorem CofinitelyWinning.not_measurable {e : Model} (h : CofinitelyWinning e)
    (hT : e.TailNoSignalling) : ¬ Measurable e.law := fun hm =>
  h.not_aemeasurable hT (Model.measurableAlong_of_measurable hm).aemeasurable

/-- The axiom-of-choice strategy as a family of point masses. -/
noncomputable def choiceModel (g : Seq → Seq) : Model := detModel (HatChoice.ioMap g)

theorem choiceModel_noSignalling (g : Seq → Seq) : (choiceModel g).NoSignalling :=
  (detModel_noSignalling_iff _).2 fun j u v h => by simp only [HatChoice.ioMap, h]

theorem choiceModel_cofinitelyWinning {g : Seq → Seq} (hg : HatChoice.IsChoice g) :
    CofinitelyWinning (choiceModel g) := by
  intro x
  change ∀ᵐ a ∂Measure.dirac (HatChoice.ioMap g (tails x)), _
  rw [ae_dirac_eq]
  exact HatChoice.finite_losers hg x

/-- The same strategy is not a Markov kernel; here from the Vitali argument of `HatChoice`. -/
theorem choiceModel_not_measurable {g : Seq → Seq} (hg : HatChoice.IsChoice g) :
    ¬ Measurable (choiceModel g).law := (HatChoice.model_not_measurable hg).1

/-- **The separation.** With families of probability measures the one-half bound fails: some
no-signalling family, a family of point masses, has all but finitely many winners on every hat
assignment, so that "share → 1/2" has probability `0` on each; it is not a kernel, nor almost
everywhere equal to one. With Markov kernels and multi-party no-signalling the bound holds. -/
theorem family_fails_kernel_holds :
    (∃ e : Model, e.NoSignalling ∧ (∃ f, e = detModel f ∧ FunctionalNS f) ∧
      (∀ x, ∀ᵐ a ∂e.law (tails x), {k | a k ≠ x k}.Finite) ∧
      (∀ x, e.law (tails x)
        {a | Tendsto (fun n : ℕ => (numWinners n (x, a) : ℝ) / n) atTop (𝓝 (1 / 2))} = 0) ∧
      ¬ Measurable e.law ∧ ¬ AEMeasurable (fun x : Seq => e.law (tails x)) coin) ∧
    ∀ (e : Model) (_ : e.NoSignalling) (hm : Measurable e.law),
      ∀ᵐ p ∂e.game (Model.measurableAlong_of_measurable hm),
        Tendsto (fun n : ℕ => (numWinners n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  obtain ⟨g, hg, -⟩ := HatChoice.exists_isChoice fun _ => false
  have hw := choiceModel_cofinitelyWinning hg
  have hNS := choiceModel_noSignalling g
  exact ⟨⟨choiceModel g, hNS, ⟨_, rfl, (detModel_noSignalling_iff _).1 hNS⟩, hw, hw.not_half,
    choiceModel_not_measurable hg, hw.not_aemeasurable hNS.tail⟩,
    fun e h hm => (comment_conjecture e h hm).2.2⟩

/-- A concrete case: a choice strategy that represents the zero class by zero. On the hats
`(1,1,1,0,0,...)` the losers are, with probability `1`, exactly players 0, 1, 2. -/
theorem example_three_losers : ∃ g, HatChoice.IsChoice g ∧
    ∀ᵐ a ∂(choiceModel g).law (tails fun k => decide (k < 3)),
      {k | a k ≠ decide (k < 3)} = {0, 1, 2} := by
  obtain ⟨g, hg, h0⟩ := HatChoice.exists_isChoice fun _ => false
  refine ⟨g, hg, ?_⟩
  change ∀ᵐ a ∂Measure.dirac (HatChoice.ioMap g (tails _)), _
  rw [ae_dirac_eq]
  change {k | HatChoice.guess g k (HatChoice.seen (fun k => decide (k < 3)) k) ≠ _} = _
  have ht : HatChoice.Tail (fun k => decide (k < 3)) (fun _ => false) :=
    ⟨3, fun j hj => by simp; omega⟩
  ext j
  rw [Set.mem_ofPred_eq, HatChoice.guess_seen hg, hg.const _ _ ht, h0]
  simp
  omega

end HatInclusion

#print axioms Bell.ofLocal_noSignalling
#print axioms Bell.det_eq_ofLocal
#print axioms Bell.det_noSignalling
#print axioms HatInclusion.kernel_iff_measurable
#print axioms HatInclusion.detModel_noSignalling_iff
#print axioms HatInclusion.detModel_measurable_iff
#print axioms HatInclusion.signalling_example
#print axioms HatInclusion.CofinitelyWinning.not_aemeasurable
#print axioms HatInclusion.family_fails_kernel_holds
#print axioms HatInclusion.example_three_losers
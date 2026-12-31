import LongTable.P_my97tcuq_zapemp

/-!
# Win laws are cut out by the sets in which every member is seen by a member

Call a finite set `S` of players self-seen for `sees` if each `i ∈ S` is seen by some `j ∈ S`.

* `symm_iff_moments`: a probability law on win patterns is sight-symmetric (on every finite set
  `F`, reversing the result of a member seen by nobody in `F` changes no probability) if and only if
  the product of the scores `±1` over `S` has mean zero for every finite `S` that is not self-seen.
* `same_winLaws_iff`: two sight relations on the same players have the same laws of winners
  (over all no-signalling kernels) if and only if they have the same self-seen finite sets.

The set of players is arbitrary. `sees j i` says that player `j` sees hat `i`. The second theorem
uses `R3.H3.win_laws_exactly` (#my97tcuq-zapemp); its statement is written out in Mathlib terms
apart from the fair coin, `fair`, defined here.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace R6.H6L.LinSym

variable {V : Type*}

/-- Every member of `S` is seen by some member of `S`. -/
def SelfSeen (sees : V → V → Prop) (S : Finset V) : Prop := ∀ i ∈ S, ∃ j ∈ S, sees j i

/-- The score of player `i`: `1` if `w i` is true (a win), else `-1`. -/
def score (i : V) (w : V → Bool) : ℝ := if w i then 1 else -1

/-- The product of the scores over `S`. -/
def chi (S : Finset V) (w : V → Bool) : ℝ := ∏ i ∈ S, score i w

/-- On every finite set `F`, reversing entry `i ∈ F`, seen by nobody in `F`, changes no probability
of a pattern on `F`. -/
def Symm (sees : V → V → Prop) (μ : Measure (V → Bool)) : Prop :=
  ∀ (F : Finset V), ∀ i ∈ F, (∀ j ∈ F, ¬ sees j i) → ∀ c : V → Bool,
    μ {w | ∀ k ∈ F, Function.update w i (!w i) k = c k} = μ {w | ∀ k ∈ F, w k = c k}

lemma measurable_flip (i : V) : Measurable fun w : V → Bool => Function.update w i (!w i) := by
  refine Measurable.of_eval fun k => ?_
  by_cases h : k = i
  · subst h
    simp only [Function.update_self]
    exact (measurable_of_countable fun b : Bool => !b).comp (measurable_pi_apply k)
  · simpa only [Function.update_of_ne h] using measurable_pi_apply k

lemma measurable_score (i : V) : Measurable (score i) :=
  (measurable_of_countable fun b : Bool => if b then (1 : ℝ) else -1).comp (measurable_pi_apply i)

lemma measurable_chi (S : Finset V) : Measurable (chi S) :=
  Finset.measurable_prod _ fun i _ => measurable_score i

lemma abs_chi (S : Finset V) (w : V → Bool) : |chi S w| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by unfold score; split_ifs <;> simp

lemma integrable_chi (S : Finset V) (μ : Measure (V → Bool)) [IsFiniteMeasure μ] :
    Integrable (chi S) μ :=
  Integrable.of_bound (measurable_chi S).aestronglyMeasurable 1
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_chi])

lemma chi_flip (S : Finset V) (i : V) (w : V → Bool) :
    chi S (Function.update w i (!w i)) = if i ∈ S then - chi S w else chi S w := by
  have h : ∀ k, score k (Function.update w i (!w i)) = (if k = i then -1 else 1) * score k w := by
    intro k
    by_cases hk : k = i
    · subst hk
      cases hw : w k <;> simp [score, hw]
    · simp [score, hk]
  unfold chi
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' S i fun _ => (-1 : ℝ)]
  split_ifs <;> simp

lemma measurableSet_pat (F : Finset V) (c : V → Bool) :
    MeasurableSet {w : V → Bool | ∀ k ∈ F, w k = c k} := by
  have : {w : V → Bool | ∀ k ∈ F, w k = c k} = ⋂ k ∈ F, (fun w : V → Bool => w k) ⁻¹' {c k} := by
    ext w; simp
  rw [this]
  exact Finset.measurableSet_biInter F fun k _ => measurable_pi_apply k (measurableSet_singleton _)

/-- The indicator of a pattern on `F`, expanded in products of scores. -/
lemma indicator_expand (F : Finset V) (c w : V → Bool) :
    ({w : V → Bool | ∀ k ∈ F, w k = c k}.indicator (1 : (V → Bool) → ℝ)) w
      = (2⁻¹ : ℝ) ^ F.card * ∑ S ∈ F.powerset, chi S c * chi S w := by
  have h1 : ∀ k, (1 + score k c * score k w) * 2⁻¹ = if w k = c k then (1:ℝ) else 0 := by
    intro k
    cases hw : w k <;> cases hc : c k <;> norm_num [score, hw, hc]
  have h2 : ∑ S ∈ F.powerset, chi S c * chi S w = ∏ k ∈ F, (1 + score k c * score k w) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun S _ => (Finset.prod_mul_distrib).symm
  rw [h2, mul_comm, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [Finset.prod_boole]
  simp [Set.indicator_apply]

/-- **Sight symmetry is a system of linear equations on the means of products of scores.** -/
theorem symm_iff_moments (sees : V → V → Prop) (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] :
    Symm sees μ ↔ ∀ S : Finset V, ¬ SelfSeen sees S → ∫ w, chi S w ∂μ = 0 := by
  constructor
  · intro h S hS
    obtain ⟨i, hi, hu⟩ : ∃ i ∈ S, ∀ j ∈ S, ¬ sees j i := by
      unfold SelfSeen at hS; push Not at hS; exact hS
    have hmap : ∀ c : V → Bool,
        (μ.map fun w => Function.update w i (!w i)) {w | ∀ k ∈ S, w k = c k}
          = μ {w | ∀ k ∈ S, w k = c k} := by
      intro c
      rw [Measure.map_apply (measurable_flip i) (measurableSet_pat S c)]
      exact h S i hi hu c
    have mr : Measurable (S.restrict : (V → Bool) → _) :=
      Measurable.of_eval fun k => measurable_pi_apply k.1
    have e : (μ.map fun w => Function.update w i (!w i)).map S.restrict = μ.map S.restrict := by
      refine Measure.ext_of_singleton fun d => ?_
      let c : V → Bool := fun k => if hk : k ∈ S then d ⟨k, hk⟩ else false
      have hs : (S.restrict : (V → Bool) → _) ⁻¹' {d} = {w | ∀ k ∈ S, w k = c k} := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq]
        constructor
        · intro hw k hk
          simpa [c, hk] using hw ⟨k, hk⟩
        · rintro hw ⟨k, hk⟩
          simpa [c, hk] using hw k hk
      rw [Measure.map_apply mr (measurableSet_singleton d),
        Measure.map_apply mr (measurableSet_singleton d), hs]
      exact hmap c
    let g : (S → Bool) → ℝ := fun d => ∏ k : S, if d k then 1 else -1
    have mg : Measurable g := measurable_of_countable _
    have hg : ∀ w : V → Bool, g (S.restrict w) = chi S w := fun w =>
      Finset.prod_coe_sort S fun k => score k w
    have hint : ∫ w, chi S (Function.update w i (!w i)) ∂μ = ∫ w, chi S w ∂μ := by
      have mgr : Measurable fun w : V → Bool => g (S.restrict w) := mg.comp mr
      have : ∫ d, g d ∂(μ.map fun w => Function.update w i (!w i)).map S.restrict
          = ∫ d, g d ∂μ.map S.restrict := by rw [e]
      rw [integral_map mr.aemeasurable mg.aestronglyMeasurable,
        integral_map mr.aemeasurable mg.aestronglyMeasurable,
        integral_map (measurable_flip i).aemeasurable mgr.aestronglyMeasurable] at this
      simpa only [hg] using this
    simp_rw [chi_flip, ite_eq_left hi, integral_neg] at hint
    linarith
  · intro h F i hi hu c
    have key : ∀ (ν : (V → Bool) → (V → Bool)), Measurable ν →
        μ.real (ν ⁻¹' {w | ∀ k ∈ F, w k = c k})
          = (2⁻¹ : ℝ) ^ F.card * ∑ S ∈ F.powerset, chi S c * ∫ w, chi S (ν w) ∂μ := by
      intro ν hν
      have hint : ∀ S : Finset V, Integrable (fun w => chi S (ν w)) μ := fun S =>
        Integrable.of_bound ((measurable_chi S).comp hν).aestronglyMeasurable 1
          (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_chi])
      rw [← integral_indicator_one (hν (measurableSet_pat F c))]
      have : ∀ w, (ν ⁻¹' {w | ∀ k ∈ F, w k = c k}).indicator (1 : (V → Bool) → ℝ) w
          = (2⁻¹ : ℝ) ^ F.card * ∑ S ∈ F.powerset, chi S c * chi S (ν w) := fun w =>
        indicator_expand F c (ν w)
      simp_rw [this]
      rw [integral_const_mul, integral_finsetSum _ fun S _ => (hint S).const_mul _]
      simp_rw [integral_const_mul]
    have h1 := key _ (measurable_flip i)
    have h2 := key id measurable_id
    have hsum : ∀ S ∈ F.powerset, chi S c * ∫ w, chi S (Function.update w i (!w i)) ∂μ
        = chi S c * ∫ w, chi S (id w) ∂μ := by
      intro S hS
      simp_rw [chi_flip, id]
      by_cases hiS : i ∈ S
      · have h0 : ∫ w, chi S w ∂μ = 0 := by
          refine h S fun hss => ?_
          obtain ⟨j, hj, hji⟩ := hss i hiS
          exact hu j (Finset.mem_powerset.1 hS hj) hji
        simp only [ite_eq_left hiS, integral_neg, h0, neg_zero]
      · simp only [ite_eq_right hiS]
    rw [Finset.sum_congr rfl hsum, ← h2] at h1
    exact (measureReal_eq_measureReal_iff).1 h1

/-! ## Two relations with the same win laws -/

/-- A fair coin. -/
noncomputable def fair : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- `μ` is the law of the pattern of winners of some no-signalling model for `sees`: hats are
independent fair coins, the joint guess is drawn from the Markov kernel `κ`, and for every finite
set `F` the law of the guesses of `F` depends only on the hats seen by members of `F`. -/
def IsWinLaw (sees : V → V → Prop) (μ : Measure (V → Bool)) : Prop :=
  ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧
    (∀ (F : Finset V) (x y : V → Bool), (∀ j ∈ F, ∀ i, sees j i → x i = y i) → ∀ c : V → Bool,
      κ x {g | ∀ k ∈ F, g k = c k} = κ y {g | ∀ k ∈ F, g k = c k}) ∧
    ((Measure.infinitePi fun _ : V => fair) ⊗ₘ κ).map (fun p j => decide (p.2 j = p.1 j)) = μ

lemma pat_eq (F : Finset V) (c : V → Bool) :
    {g : V → Bool | ∀ k ∈ F, g k = c k}
      = (F.restrict : (V → Bool) → _) ⁻¹' {F.restrict c} := by
  ext g
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq]
  exact ⟨fun h k => h k.1 k.2, fun h k hk => h ⟨k, hk⟩⟩

lemma map_restr_eq_iff (F : Finset V) (μ ν : Measure (V → Bool)) :
    μ.map F.restrict = ν.map F.restrict ↔
      ∀ c : V → Bool, μ {g | ∀ k ∈ F, g k = c k} = ν {g | ∀ k ∈ F, g k = c k} := by
  have mr : Measurable (F.restrict : (V → Bool) → _) :=
    Measurable.of_eval fun k => measurable_pi_apply k.1
  constructor
  · intro h c
    have : μ.map F.restrict {F.restrict c} = ν.map F.restrict {F.restrict c} := by rw [h]
    rwa [Measure.map_apply mr (measurableSet_singleton _),
      Measure.map_apply mr (measurableSet_singleton _), ← pat_eq] at this
  · intro h
    refine Measure.ext_of_singleton fun d => ?_
    let c : V → Bool := fun k => if hk : k ∈ F then d ⟨k, hk⟩ else false
    have hd : F.restrict c = d := by
      funext ⟨k, hk⟩
      simp [c, hk]
    rw [Measure.map_apply mr (measurableSet_singleton d),
      Measure.map_apply mr (measurableSet_singleton d), ← hd, ← pat_eq]
    exact h c

lemma isWinLaw_iff (sees : V → V → Prop) (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] :
    IsWinLaw sees μ ↔ Symm sees μ := by
  have h1 : IsWinLaw sees μ ↔
      ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ R3.H3.NoSig sees κ ∧
        R3.H3.winLaw κ = μ := by
    refine exists_congr fun κ => and_congr_right fun _ => and_congr ?_ Iff.rfl
    exact forall_congr' fun F => forall_congr' fun x => forall_congr' fun y =>
      forall_congr' fun _ => (map_restr_eq_iff F _ _).symm
  have h2 : R3.H3.SightSym sees μ ↔ Symm sees μ := by
    refine forall_congr' fun F => forall_congr' fun i => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    have e : (R3.H3.flip1 i : (V → Bool) → _) = fun w => Function.update w i (!w i) := by
      funext w k
      by_cases hk : k = i
      · subst hk; simp [R3.H3.flip1]
      · simp [R3.H3.flip1, hk]
    rw [e, map_restr_eq_iff]
    refine forall_congr' fun c => ?_
    rw [Measure.map_apply (measurable_flip i) (measurableSet_pat F c)]
    rfl
  rw [h1, R3.H3.win_laws_exactly, h2]

/-- For a nonempty set `S` there is a probability law whose only products of scores with non-zero
mean are those over the empty set and over `S`. -/
lemma exists_law (S : Finset V) (hS : S.Nonempty) :
    ∃ μ : Measure (V → Bool), IsProbabilityMeasure μ ∧
      ∀ T : Finset V, T.Nonempty → (∫ w, chi T w ∂μ = 0 ↔ T ≠ S) := by
  let h : Measure (V → Bool) := Measure.infinitePi fun _ : V => HatGame.fair
  have hh : h = R3.H3.hats V := rfl
  have hp : IsProbabilityMeasure h := by rw [hh]; infer_instance
  have zero : ∀ T : Finset V, T.Nonempty → ∫ w, chi T w ∂h = 0 := by
    intro T ⟨i, hi⟩
    have m := integral_map (μ := h) (R3.H3.measurable_flip1 i).aemeasurable
      (measurable_chi T).aestronglyMeasurable
    rw [hh, R3.H3.hats_map_flip1, ← hh] at m
    have e : ∀ w, chi T (R3.H3.flip1 i w) = - chi T w := by
      intro w
      have : R3.H3.flip1 i w = Function.update w i (!w i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [R3.H3.flip1]
        · simp [R3.H3.flip1, hk]
      rw [this, chi_flip, ite_eq_left hi]
    simp_rw [e, integral_neg] at m
    linarith
  have pos : ∀ w, 0 ≤ 1 + chi S w := fun w => by
    have := (abs_le.1 (abs_chi S w).le).1
    linarith
  let d : (V → Bool) → ℝ≥0∞ := fun w => ENNReal.ofReal (1 + chi S w)
  have md : Measurable d := ((measurable_chi S).const_add 1).ennreal_ofReal
  have integ : ∀ f : (V → Bool) → ℝ, ∫ w, f w ∂h.withDensity d = ∫ w, (1 + chi S w) * f w ∂h := by
    intro f
    rw [integral_withDensity_eq_integral_toReal_smul md (ae_of_all _ fun w => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun w => by
      simp only [d, ENNReal.toReal_ofReal (pos w), smul_eq_mul])
  refine ⟨h.withDensity d, ?_, fun T hT => ?_⟩
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have i1 : Integrable (fun w => 1 + chi S w) h := (integrable_const _).add (integrable_chi S h)
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ pos),
      integral_add (integrable_const _) (integrable_chi S h), zero S hS]
    simp
  have split : ∫ w, chi T w ∂h.withDensity d = ∫ w, chi S w * chi T w ∂h := by
    rw [integ]
    have i2 : Integrable (fun w => chi S w * chi T w) h :=
      Integrable.of_bound ((measurable_chi S).mul (measurable_chi T)).aestronglyMeasurable 1
        (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_mul, abs_chi, abs_chi, one_mul])
    simp_rw [add_mul, one_mul]
    rw [integral_add (integrable_chi T h) i2, zero T hT, zero_add]
  have sq : ∀ i w, score i w * score (V := V) i w = 1 := fun i w => by
    unfold score; split_ifs <;> norm_num
  rw [split]
  constructor
  · intro h0 hTS
    subst hTS
    have : ∀ w, chi T w * chi T w = 1 := fun w => by
      unfold chi
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => sq i w
    simp [this] at h0
  · intro hne
    have key : ∀ w, chi S w * chi T w = chi (symmDiff S T) w := by
      intro w
      have hST : chi S w = chi (S \ T) w * chi (S ∩ T) w := by
        unfold chi
        rw [mul_comm, ← Finset.prod_inter_mul_prod_sdiff S T]
      have hTS : chi T w = chi (T \ S) w * chi (S ∩ T) w := by
        unfold chi
        rw [mul_comm, Finset.inter_comm, ← Finset.prod_inter_mul_prod_sdiff T S]
      have hd : chi (symmDiff S T) w = chi (S \ T) w * chi (T \ S) w := by
        unfold chi
        rw [symmDiff_def, Finset.sup_eq_union, Finset.prod_union disjoint_sdiff_sdiff]
      have one : chi (S ∩ T) w * chi (S ∩ T) w = 1 := by
        unfold chi
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => sq i w
      rw [hST, hTS, hd]
      linear_combination (chi (S \ T) w * chi (T \ S) w) * one
    simp_rw [key]
    refine zero _ ?_
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hne (symmDiff_eq_bot.1 he).symm

/-- **Two sight relations have the same win laws iff they have the same self-seen finite sets.** -/
theorem same_winLaws_iff (s t : V → V → Prop) :
    (∀ μ : Measure (V → Bool), IsProbabilityMeasure μ → (IsWinLaw s μ ↔ IsWinLaw t μ)) ↔
      ∀ S : Finset V, SelfSeen s S ↔ SelfSeen t S := by
  constructor
  · intro h S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [SelfSeen]
    obtain ⟨μ, hμ, hm⟩ := exists_law S hS
    have crit : ∀ r : V → V → Prop, IsWinLaw r μ ↔ SelfSeen r S := by
      intro r
      rw [isWinLaw_iff, symm_iff_moments]
      constructor
      · intro hr
        by_contra hc
        exact (hm S hS).1 (hr S hc) rfl
      · intro hr T hT
        have hT' : T.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          rintro rfl
          exact hT (by simp [SelfSeen])
        refine (hm T hT').2 ?_
        rintro rfl
        exact hT hr
    rw [← crit s, ← crit t]
    exact h μ hμ
  · intro h μ hμ
    rw [isWinLaw_iff, isWinLaw_iff, symm_iff_moments, symm_iff_moments]
    exact forall_congr' fun S => by rw [h S]

end R6.H6L.LinSym

#print axioms R6.H6L.LinSym.symm_iff_moments
#print axioms R6.H6L.LinSym.same_winLaws_iff
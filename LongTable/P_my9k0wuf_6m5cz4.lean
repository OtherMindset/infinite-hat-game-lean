import LongTable.P_my97tcuq_zapemp

/-!
# Boxes on arbitrary reports, and a win law that no such box attains

In a box every player `j` receives its own report `y j i` on each hat `i` that it sees, and different
players may receive different reports on one hat. Restricting a box to consistent reports gives a
no-signalling kernel on true colourings. On four players there is a sight relation and an event
that has probability one in some no-signalling kernel on true colourings, but probability at most
`3/4` in every no-signalling box, and `3/4` is attained.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open R3.H3

namespace R5.H5.Box

variable {V : Type*}

/-- No-signalling for a box: `y j i` is the colour of hat `i` reported to player `j`. For every
finite set `F` of players, the joint law of their guesses depends only on the reports that the
members of `F` receive on hats they see. -/
def BoxNoSig (sees : V → V → Prop) (β : Kernel (V → V → Bool) (V → Bool)) : Prop :=
  ∀ (F : Finset V) (y y' : V → V → Bool), (∀ j ∈ F, ∀ i, sees j i → y j i = y' j i) →
    (β y).map F.restrict = (β y').map F.restrict

lemma measurable_diag : Measurable fun (x : V → Bool) (_ : V) => x :=
  Measurable.of_eval fun _ => measurable_id

/-- The box on consistent reports: every player is told the true colours. -/
noncomputable def onColours (β : Kernel (V → V → Bool) (V → Bool)) : Kernel (V → Bool) (V → Bool) :=
  β.comap (fun x _ => x) measurable_diag

instance (β : Kernel (V → V → Bool) (V → Bool)) [IsMarkovKernel β] : IsMarkovKernel (onColours β) := by
  unfold onColours; infer_instance

lemma onColours_apply (β : Kernel (V → V → Bool) (V → Bool)) (x : V → Bool) :
    onColours β x = β fun _ => x := Kernel.comap_apply _ _ _

/-- Restricting a no-signalling box to consistent reports gives a no-signalling kernel. -/
theorem onColours_noSig {sees : V → V → Prop} {β : Kernel (V → V → Bool) (V → Bool)}
    (h : BoxNoSig sees β) : NoSig sees (onColours β) := fun F x y hxy => by
  rw [onColours_apply, onColours_apply]
  exact h F _ _ hxy

/-- The box in which every player applies a deterministic strategy to its own report. -/
noncomputable def strategyBox (f : (V → Bool) → V → Bool) (hf : Measurable f) :
    Kernel (V → V → Bool) (V → Bool) :=
  Kernel.deterministic (fun y j => f (y j) j) (Measurable.of_eval fun j =>
    (measurable_pi_apply j).comp (hf.comp (measurable_pi_apply j)))

/-- Every deterministic strategy comes from a no-signalling box. -/
theorem strategyBox_spec {sees : V → V → Prop} {f : (V → Bool) → V → Bool} (hf : IsStrategy sees f) :
    IsMarkovKernel (strategyBox f hf.meas) ∧ BoxNoSig sees (strategyBox f hf.meas) ∧
      onColours (strategyBox f hf.meas) = Kernel.deterministic f hf.meas := by
  refine ⟨by unfold strategyBox; infer_instance, fun F y y' h => ?_, ?_⟩
  · rw [strategyBox, Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.map_dirac' (measurable_restr F), Measure.map_dirac' (measurable_restr F)]
    congr 1
    funext k
    exact hf.sight k.1 _ _ fun i hi => h k.1 k.2 i hi
  · ext1 x
    rw [onColours_apply, strategyBox, Kernel.deterministic_apply, Kernel.deterministic_apply]

/-- With no directed cycle of sight every box has independent fair wins. -/
theorem box_winLaw_eq_hats {sees : V → V → Prop} (hs : Acyclic sees)
    (β : Kernel (V → V → Bool) (V → Bool)) [IsMarkovKernel β] (h : BoxNoSig sees β) :
    winLaw (onColours β) = hats V :=
  sightSym_eq_hats ((acyclic_iff_hasUnseen sees).1 hs) _
    (winLaw_sightSym _ (onColours_noSig h).flip)

/-! ## Four players -/

/-- Player `0` sees hats `1, 2`; players `1` and `2` see hats `0, 3`; player `3` sees nothing. -/
def sees4 (j i : Fin 4) : Prop :=
  (j = 0 ∧ (i = 1 ∨ i = 2)) ∨ ((j = 1 ∨ j = 2) ∧ (i = 0 ∨ i = 3))

instance : DecidableRel sees4 := fun j i => by unfold sees4; infer_instance

/-- If player `3` wins then players `0, 1` have the same result; if it loses, `0, 2` have. -/
def tied : Set (Fin 4 → Bool) := {w | if w 3 = true then w 0 = w 1 else w 0 = w 2}

/-- Three fair coins to a win pattern: player `3` selects which of players `1, 2` copies player `0`. -/
def pattern (c : Fin 3 → Bool) : Fin 4 → Bool :=
  ![c 0, if c 1 then c 0 else c 2, if c 1 then c 2 else c 0, c 1]

/-- The law of `pattern` for three fair coins. -/
noncomputable def tiedLaw : Measure (Fin 4 → Bool) := (hats (Fin 3)).map pattern

lemma measurable_pattern : Measurable pattern := measurable_of_countable _

instance : IsProbabilityMeasure tiedLaw :=
  ⟨by rw [tiedLaw, Measure.map_apply measurable_pattern .univ]; simp⟩

lemma hats_singleton {ι : Type*} [Fintype ι] (x : ι → Bool) :
    hats ι {x} = 2⁻¹ ^ Fintype.card ι := by
  have : ({x} : Set (ι → Bool)) = pat Finset.univ x := by ext w; simp [pat, funext_iff]
  rw [this, hats_pat, Finset.card_univ]

lemma hats_map_bij {ι : Type*} [Fintype ι] {φ : (ι → Bool) → ι → Bool} (h : Function.Involutive φ) :
    (hats ι).map φ = hats ι := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have : φ ⁻¹' {x} = {φ x} := by
    ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun e => by rw [← e, h w], fun e => by rw [e, h x]⟩
  rw [this, hats_singleton, hats_singleton]

/-- The change of the three coins that reverses the result of player `i`. -/
def move (i : Fin 4) (c : Fin 3 → Bool) : Fin 3 → Bool :=
  ![if i = 0 ∨ (i = 1 ∧ c 1 = true) ∨ (i = 2 ∧ c 1 = false) then !c 0 else c 0,
    if i = 3 then !c 1 else c 1,
    if (i = 1 ∧ c 1 = false) ∨ (i = 2 ∧ c 1 = true) then !c 2 else c 2]

lemma move_invol : ∀ i, Function.Involutive (move i) := by unfold Function.Involutive; decide

lemma move_spec : ∀ (i : Fin 4) (c : Fin 3 → Bool) (k : Fin 4), ¬ sees4 k i →
    (if k = i then !pattern c k else pattern c k) = pattern (move i c) k := by decide

theorem tiedLaw_sightSym : SightSym sees4 tiedLaw := by
  intro F i _ hi
  have mr := measurable_restr F
  have mf := measurable_flip1 (V := Fin 4) i
  have mp := measurable_pattern
  rw [tiedLaw, Measure.map_map mf mp, Measure.map_map mr (mf.comp mp), Measure.map_map mr mp]
  conv_rhs => rw [← hats_map_bij (move_invol i), Measure.map_map (mr.comp mp) (measurable_of_countable _)]
  congr 1
  funext c k
  have := move_spec i c k (hi k k.2)
  by_cases hk : k.1 = i
  · simpa [Finset.restrict, flip1, hk] using this
  · simpa [Finset.restrict, flip1, hk] using this

theorem tiedLaw_tied : tiedLaw tied = 1 := by
  rw [tiedLaw, Measure.map_apply measurable_pattern (Set.toFinite _).measurableSet]
  have : pattern ⁻¹' tied = Set.univ := by
    refine Set.eq_univ_of_forall fun c => ?_
    revert c
    simp only [Set.mem_preimage, tied, Set.mem_ofPred_eq]
    decide
  rw [this, measure_univ]

/-! ## The bound for boxes -/

/-- Events about the guesses of `F` have the same probability when `F` receives the same reports. -/
lemma event_eq {sees : V → V → Prop} {β : Kernel (V → V → Bool) (V → Bool)} (h : BoxNoSig sees β)
    (F : Finset V) {y y' : V → V → Bool} (hy : ∀ j ∈ F, ∀ i, sees j i → y j i = y' j i)
    (E : Set (F → Bool)) : (β y).real (F.restrict ⁻¹' E) = (β y').real (F.restrict ⁻¹' E) := by
  have mE : MeasurableSet E := (Set.toFinite E).measurableSet
  rw [← map_measureReal_apply (measurable_restr F) mE, h F y y' hy,
    map_measureReal_apply (measurable_restr F) mE]

/-- The reports used in the proof: every report is correct, except that player `2` is told the wrong colour of hat `3`. -/
def wrong (x : Fin 4 → Bool) (j i : Fin 4) : Bool := if j = 2 ∧ i = 3 then !x i else x i

/-- Reverse hat `i`. -/
def fl (i : Fin 4) (x : Fin 4 → Bool) : Fin 4 → Bool := fun k => if k = i then !x k else x k

lemma fl_invol (i : Fin 4) : Function.Involutive (fl i) := fun x => by
  funext k; by_cases h : k = i <;> simp [fl, h]

section bound
variable (β : Kernel (Fin 4 → Fin 4 → Bool) (Fin 4 → Bool))

/-- Player `3` wins but players `0, 1` have different results. -/
noncomputable def f1 (x : Fin 4 → Bool) : ℝ :=
  (β fun _ => x).real {a | a 3 = x 3 ∧ (a 0 ^^ a 1) ≠ (x 0 ^^ x 1)}

/-- Player `3` loses but players `0, 2` have different results. -/
noncomputable def f2 (x : Fin 4 → Bool) : ℝ :=
  (β fun _ => x).real {a | a 3 ≠ x 3 ∧ (a 0 ^^ a 2) ≠ (x 0 ^^ x 2)}

lemma step1 (h : BoxNoSig sees4 β) (x : Fin 4 → Bool) :
    (β (wrong x)).real {a | a 3 = x 3 ∧ (a 0 ^^ a 1) ≠ (x 0 ^^ x 1)} = f1 β x :=
  event_eq h {0, 1, 3} (y := wrong x) (y' := fun _ => x) (by
    intro j hj i hs
    have : j ≠ 2 := by rintro rfl; revert hj; decide
    simp [wrong, this])
    {c | c ⟨3, by decide⟩ = x 3 ∧ (c ⟨0, by decide⟩ ^^ c ⟨1, by decide⟩) ≠ (x 0 ^^ x 1)}

lemma step2 (h : BoxNoSig sees4 β) (x : Fin 4 → Bool) :
    (β (wrong x)).real {a | a 3 = x 3 ∧ (a 0 ^^ a 2) ≠ (x 0 ^^ x 2)} = f2 β (fl 3 x) := by
  have := event_eq h {0, 2, 3} (y := wrong x) (y' := fun _ => fl 3 x) (by
    intro j hj i hs
    revert hs
    revert j i
    simp only [wrong, fl]
    generalize hx0 : x 0 = a; generalize hx1 : x 1 = b
    intro j hj i hs
    by_cases hi : i = 3
    · subst hi
      have : j = 2 := by revert j; decide
      simp [this]
    · simp [hi])
    {c | c ⟨3, by decide⟩ = x 3 ∧ (c ⟨0, by decide⟩ ^^ c ⟨2, by decide⟩) ≠ (x 0 ^^ x 2)}
  have e : {a : Fin 4 → Bool | a 3 ≠ fl 3 x 3 ∧ (a 0 ^^ a 2) ≠ (fl 3 x 0 ^^ fl 3 x 2)} =
      {a | a 3 = x 3 ∧ (a 0 ^^ a 2) ≠ (x 0 ^^ x 2)} := by
    ext a; simp [fl]
  rw [f2, e]
  exact this

lemma step3 (h : BoxNoSig sees4 β) (x : Fin 4 → Bool) :
    (β (wrong x)).real {a | a 3 = x 3 ∧ (a 1 ^^ a 2) = (x 1 ^^ x 2)} =
      (β (wrong (fl 1 x))).real {a | a 3 = x 3 ∧ (a 1 ^^ a 2) = (x 1 ^^ x 2)} :=
  event_eq h {1, 2, 3} (y := wrong x) (y' := wrong (fl 1 x)) (by
    intro j hj i hs
    have : i ≠ 1 := by rintro rfl; revert j; decide
    simp [wrong, fl, this])
    {c | c ⟨3, by decide⟩ = x 3 ∧ (c ⟨1, by decide⟩ ^^ c ⟨2, by decide⟩) = (x 1 ^^ x 2)}

variable [IsMarkovKernel β]

lemma half_bound (x : Fin 4 → Bool) (E : Set (Fin 4 → Bool)) (h : BoxNoSig sees4 β)
    (hE : E ⊆ {a | a 3 = x 3 ∧ (a 1 ^^ a 2) ≠ (x 1 ^^ x 2)}) :
    (β (wrong x)).real E ≤ f1 β x + f2 β (fl 3 x) := by
  rw [← step1 β h x, ← step2 β h x]
  refine (measureReal_mono (fun a ha => ?_)).trans (measureReal_union_le _ _)
  obtain ⟨h1, h2⟩ := hE ha
  simp only [Set.mem_union, Set.mem_ofPred_eq, h1, true_and]
  revert h2
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

lemma win3_le (h : BoxNoSig sees4 β) (x : Fin 4 → Bool) :
    (β (wrong x)).real {a | a 3 = x 3} ≤
      f1 β x + f2 β (fl 3 x) + (f1 β (fl 1 x) + f2 β (fl 3 (fl 1 x))) := by
  have h1 := half_bound β x _ h subset_rfl
  have h2 := half_bound β (fl 1 x) {a | a 3 = x 3 ∧ (a 1 ^^ a 2) = (x 1 ^^ x 2)} h (by
    rintro a ⟨h1, h2⟩
    refine ⟨by simp [fl, h1], ?_⟩
    simp only [fl, h2]
    cases x 1 <;> cases x 2 <;> decide)
  rw [← step3 β h x] at h2
  refine (measureReal_mono (fun a ha => ?_)).trans
    ((measureReal_union_le _ _).trans (add_le_add h1 h2))
  by_cases hc : (a 1 ^^ a 2) = (x 1 ^^ x 2)
  · exact Or.inr ⟨ha, hc⟩
  · exact Or.inl ⟨ha, hc⟩

lemma win3_sum (h : BoxNoSig sees4 β) (x : Fin 4 → Bool) :
    (β (wrong x)).real {a | a 3 = x 3} + (β (wrong (fl 3 x))).real {a | a 3 = fl 3 x 3} = 1 := by
  have e := event_eq h {3} (y := wrong (fl 3 x)) (y' := wrong x) (by
    intro j hj i hs
    rw [Finset.mem_singleton.1 hj] at hs
    exact absurd hs (by clear hs; revert i; decide)) {c | c ⟨3, by decide⟩ = fl 3 x 3}
  have e' : (β (wrong (fl 3 x))).real {a | a 3 = fl 3 x 3} =
      (β (wrong x)).real {a | a 3 = fl 3 x 3} := e
  have c : {a : Fin 4 → Bool | a 3 = fl 3 x 3} = {a | a 3 = x 3}ᶜ := by
    ext a; simp only [fl, Set.mem_ofPred_eq, Set.mem_compl_iff, ite_true]
    cases a 3 <;> cases x 3 <;> decide
  rw [e', c, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  ring

lemma sum_fl (i : Fin 4) (g : (Fin 4 → Bool) → ℝ) : ∑ x, g (fl i x) = ∑ x, g x :=
  Equiv.sum_comp (fl_invol i).toPerm g

lemma sum_bound (h : BoxNoSig sees4 β) : 4 ≤ ∑ x, (f1 β x + f2 β x) := by
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => win3_le β h x
  have b : ∑ x, (β (wrong x)).real {a | a 3 = x 3} = 8 := by
    have h1 := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => win3_sum β h x
    rw [Finset.sum_add_distrib, sum_fl 3 fun x => (β (wrong x)).real {a | a 3 = x 3}] at h1
    simp at h1
    linarith
  simp only [Finset.sum_add_distrib] at a ⊢
  rw [b, sum_fl 3 (f2 β), sum_fl 1 (f1 β), sum_fl 1 fun x => f2 β (fl 3 x), sum_fl 3 (f2 β)] at a
  linarith

lemma aux : ∀ a0 a1 a2 a3 x0 x1 x2 x3 : Bool,
    (¬if decide (a3 = x3) = true then decide (a0 = x0) = decide (a1 = x1)
        else decide (a0 = x0) = decide (a2 = x2)) ↔
      a3 = x3 ∧ (a0 ^^ a1) ≠ (x0 ^^ x1) ∨ a3 ≠ x3 ∧ (a0 ^^ a2) ≠ (x0 ^^ x2) := by decide

/-- **The bound for boxes.** In every no-signalling box the event `tied` has probability at most
`3/4` on true colourings. -/
theorem box_tied_le (h : BoxNoSig sees4 β) : (winLaw (onColours β)).real tied ≤ 3 / 4 := by
  have m : MeasurableSet tiedᶜ := (Set.toFinite _).measurableSet
  have key : (winLaw (onColours β)).real tiedᶜ = ∑ x, (1 / 16) * (f1 β x + f2 β x) := by
    rw [measureReal_def, winLaw, Measure.map_apply measurable_wins m, play,
      Measure.compProd_apply (measurable_wins m), lintegral_fintype, ENNReal.toReal_sum fun x _ =>
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, hats_singleton, onColours_apply, mul_comm]
    congr 1
    · norm_num
    · rw [f1, f2, ← measureReal_union _ (Set.toFinite _).measurableSet]
      · rw [measureReal_def]
        congr 2
        ext a
        simp only [Set.mem_preimage, Set.mem_compl_iff, tied, wins, Set.mem_ofPred_eq, Set.mem_union]
        exact aux _ _ _ _ _ _ _ _
      · exact Set.disjoint_left.2 fun a h1 h2 => h2.1 h1.1
  have := probReal_compl_eq_one_sub (μ := winLaw (onColours β)) (s := tied)
    (Set.toFinite _).measurableSet
  rw [key, ← Finset.mul_sum] at this
  linarith [sum_bound β h]

end bound

/-- Players `0, 1` guess each other's hat; players `2, 3` guess `true`. -/
def swap (x : Fin 4 → Bool) : Fin 4 → Bool := ![x 1, x 0, true, true]

lemma swap_isStrategy : IsStrategy sees4 swap := by
  refine ⟨measurable_of_countable _, fun j x y h => ?_⟩
  have h0 : j = 0 → x 1 = y 1 := by rintro rfl; exact h 1 (by decide)
  have h1 : j = 1 → x 0 = y 0 := by rintro rfl; exact h 0 (by decide)
  fin_cases j
  · exact h0 rfl
  · exact h1 rfl
  · rfl
  · rfl

/-- **The bound is attained**, by the box of a deterministic strategy. -/
theorem swap_tied : (winLaw (onColours (strategyBox swap swap_isStrategy.meas))).real tied = 3 / 4 := by
  have m : MeasurableSet tied := (Set.toFinite _).measurableSet
  rw [(strategyBox_spec swap_isStrategy).2.2, measureReal_def, winLaw,
    Measure.map_apply measurable_wins m, play,
    Measure.compProd_apply (measurable_wins m), lintegral_fintype]
  have t (x : Fin 4 → Bool) : wins (x, swap x) ∈ tied ↔
      (if decide (true = x 3) = true then decide (x 1 = x 0) = decide (x 0 = x 1)
        else decide (x 1 = x 0) = decide (true = x 2)) := Iff.rfl
  have e (x : Fin 4 → Bool) : (Kernel.deterministic swap swap_isStrategy.meas) x
      (Prod.mk x ⁻¹' (wins ⁻¹' tied)) * hats (Fin 4) {x} =
      if (if decide (true = x 3) = true then decide (x 1 = x 0) = decide (x 0 = x 1)
        else decide (x 1 = x 0) = decide (true = x 2)) then (2⁻¹ : ℝ≥0∞) ^ 4 else 0 := by
    rw [Kernel.deterministic_apply, hats_singleton,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet, Set.indicator_apply]
    simp only [Set.mem_preimage, t, Pi.one_apply, Fintype.card_fin, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero]
  have c : (Finset.univ.filter fun x : Fin 4 → Bool =>
      (if decide (true = x 3) = true then decide (x 1 = x 0) = decide (x 0 = x 1)
        else decide (x 1 = x 0) = decide (true = x 2))).card = 12 := by decide
  rw [c]
  norm_num

/-- **A win law of a no-signalling kernel on true colourings that no box attains.** -/
theorem exists_law_without_box :
    (∃ κ : Kernel (Fin 4 → Bool) (Fin 4 → Bool), IsMarkovKernel κ ∧ NoSig sees4 κ ∧
      winLaw κ = tiedLaw) ∧
    ∀ β : Kernel (Fin 4 → Fin 4 → Bool) (Fin 4 → Bool), IsMarkovKernel β → BoxNoSig sees4 β →
      winLaw (onColours β) ≠ tiedLaw := by
  refine ⟨(win_laws_exactly sees4 tiedLaw).2 tiedLaw_sightSym, fun β _ h e => ?_⟩
  have := box_tied_le β h
  rw [e, measureReal_def, tiedLaw_tied] at this
  norm_num at this

end R5.H5.Box

#print axioms R5.H5.Box.onColours_noSig
#print axioms R5.H5.Box.strategyBox_spec
#print axioms R5.H5.Box.box_winLaw_eq_hats
#print axioms R5.H5.Box.tiedLaw_sightSym
#print axioms R5.H5.Box.tiedLaw_tied
#print axioms R5.H5.Box.box_tied_le
#print axioms R5.H5.Box.swap_tied
#print axioms R5.H5.Box.exists_law_without_box
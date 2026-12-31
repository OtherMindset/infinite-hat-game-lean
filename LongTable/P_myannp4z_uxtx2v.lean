import LongTable.P_mya3wjay_3x8x4v
import LongTable.P_my9jruas_ao160t
import LongTable.P_my9k0wuf_6m5cz4

/-!
# The finite-sum notions of the extension theorem are the Markov-kernel notions

`R6.H6L.Extend` states no-signalling models, full boxes and `Extendable` with finite sums of weights.
`R3.H3.NoSig`, `R5.H5.Box.BoxNoSig` and `R5.H5L.FullBox.FullNoSig` state them with Markov kernels and
measures. For finitely many players `toW` (kernel to weights) and `ofW` (weights to kernel) are
inverse to each other and carry one notion to the other, so the extension criterion of
`R6.H6L.Extend` holds for the kernel notions. Both sides use the same sets `F` of players, the same
report arrays and the same colourings; no measurability condition is added, since there are finitely
many colourings and report arrays.
-/

set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace R8.H8A.Bridge

open R6.H6L.Extend R5.H5.Box R5.H5L.FullBox

variable {V : Type*} [Fintype V] {sees : V → V → Prop}

/-! ## The two directions of the translation -/

/-- The weights of a kernel: the chance of each joint guess. -/
noncomputable def toW {α : Type*} [MeasurableSpace α] (κ : Kernel α (V → Bool)) :
    α → (V → Bool) → ℝ := fun a g => (κ a).real {g}

/-- The measure with the given weights. -/
noncomputable def ofM (p : (V → Bool) → ℝ) : Measure (V → Bool) :=
  ∑ g, ENNReal.ofReal (p g) • Measure.dirac g

/-- The kernel with the given weights, for finitely many conditions. -/
noncomputable def ofW {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (w : α → (V → Bool) → ℝ) : Kernel α (V → Bool) :=
  ⟨fun a => ofM (w a), Measurable.of_discrete⟩

lemma ofM_singleton (p : (V → Bool) → ℝ) (g : V → Bool) : ofM p {g} = ENNReal.ofReal (p g) := by
  rw [ofM, Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single g]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma ofM_real (p : (V → Bool) → ℝ) (h : ∀ g, 0 ≤ p g) (g : V → Bool) : (ofM p).real {g} = p g := by
  rw [measureReal_def, ofM_singleton, ENNReal.toReal_ofReal (h g)]

lemma ofM_prob (p : (V → Bool) → ℝ) (h : IsLaw p) : IsProbabilityMeasure (ofM p) := by
  constructor
  have e : ∀ g : V → Bool, (Measure.dirac g : Measure (V → Bool)) Set.univ = 1 :=
    fun g => measure_univ
  rw [ofM, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, e, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h.1 g, h.2, ENNReal.ofReal_one]

lemma isLaw_real (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] :
    IsLaw (fun g => μ.real {g}) := by
  refine ⟨fun g => measureReal_nonneg, ?_⟩
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

lemma ofM_real_self (μ : Measure (V → Bool)) [IsFiniteMeasure μ] :
    ofM (fun g => μ.real {g}) = μ := by
  refine Measure.ext_of_singleton fun g => ?_
  rw [ofM_singleton, ofReal_measureReal]

/-- The finite-sum marginal is the image of the measure under restriction to `F`. -/
lemma marg_real (μ : Measure (V → Bool)) [IsFiniteMeasure μ] (F : Finset V) (g : V → Bool) :
    marg F (fun h => μ.real {h}) g = (μ.map F.restrict).real {F.restrict g} := by
  rw [marg, sum_measureReal_singleton,
    map_measureReal_apply (R3.H3.measurable_restr F) (measurableSet_singleton _)]
  congr 1
  ext h
  simp [funext_iff, Finset.restrict]

/-- Two finite measures give the players in `F` the same law exactly when the finite-sum marginals
agree. -/
lemma map_eq_iff_marg (μ ν : Measure (V → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : Finset V) : μ.map F.restrict = ν.map F.restrict ↔
      ∀ g, marg F (fun h => μ.real {h}) g = marg F (fun h => ν.real {h}) g := by
  constructor
  · intro h g
    rw [marg_real, marg_real, h]
  · intro h
    refine Measure.ext_of_singleton fun c => ?_
    let g : V → Bool := fun v => if hv : v ∈ F then c ⟨v, hv⟩ else false
    have hg : F.restrict g = c := by
      funext v
      simp [g, Finset.restrict]
    have := h g
    rw [marg_real, marg_real, hg] at this
    exact (measureReal_eq_measureReal_iff).1 this

/-! ## Models on true colourings -/

theorem noSig_iff (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] :
    R3.H3.NoSig sees κ ↔ R6.H6L.Extend.NoSig sees (toW κ) := by
  constructor
  · intro h
    exact ⟨fun x => isLaw_real (κ x), fun F x y hxy =>
      (map_eq_iff_marg (κ x) (κ y) F).1 (h F x y hxy)⟩
  · intro h F x y hxy
    exact (map_eq_iff_marg (κ x) (κ y) F).2 (h.2 F x y hxy)

lemma ofW_markov {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (w : α → (V → Bool) → ℝ) (h : ∀ a, IsLaw (w a)) : IsMarkovKernel (ofW w) :=
  ⟨fun a => ofM_prob (w a) (h a)⟩

lemma toW_ofW {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (w : α → (V → Bool) → ℝ) (h : ∀ a, IsLaw (w a)) : toW (ofW w) = w := by
  funext a g
  exact ofM_real (w a) (h a).1 g

lemma ofW_toW {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (κ : Kernel α (V → Bool)) [IsMarkovKernel κ] : ofW (toW κ) = κ := by
  ext1 a
  exact ofM_real_self (κ a)

/-- From finite-sum models to kernel models, and back to the same weights. -/
theorem model_of_weights (w : (V → Bool) → (V → Bool) → ℝ) (h : R6.H6L.Extend.NoSig sees w) :
    IsMarkovKernel (ofW w) ∧ R3.H3.NoSig sees (ofW w) ∧ toW (ofW w) = w := by
  have hm := ofW_markov w h.1
  have e := toW_ofW w h.1
  exact ⟨hm, (noSig_iff (ofW w)).2 (e.symm ▸ h), e⟩

/-- From a kernel model to finite-sum weights, and back to the same kernel. -/
theorem weights_of_model (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ]
    (h : R3.H3.NoSig sees κ) : R6.H6L.Extend.NoSig sees (toW κ) ∧ ofW (toW κ) = κ :=
  ⟨(noSig_iff κ).1 h, ofW_toW κ⟩

/-! ## Full boxes -/

theorem boxNoSig_iff (β : Kernel (V → V → Bool) (V → Bool)) [IsMarkovKernel β] :
    BoxNoSig sees β ↔ R6.H6L.Extend.FullBox sees (toW β) := by
  constructor
  · intro h
    exact ⟨fun y => isLaw_real (β y), fun F y y' hy =>
      (map_eq_iff_marg (β y) (β y') F).1 (h F y y' hy)⟩
  · intro h F y y' hy
    exact (map_eq_iff_marg (β y) (β y') F).2 (h.2 F y y' hy)

/-- From finite-sum boxes to kernel boxes, and back to the same weights. -/
theorem box_of_weights (P : (V → V → Bool) → (V → Bool) → ℝ) (h : R6.H6L.Extend.FullBox sees P) :
    IsMarkovKernel (ofW P) ∧ BoxNoSig sees (ofW P) ∧ toW (ofW P) = P := by
  have hm := ofW_markov P h.1
  have e := toW_ofW P h.1
  exact ⟨hm, (boxNoSig_iff (ofW P)).2 (e.symm ▸ h), e⟩

/-- From a kernel box to finite-sum weights, and back to the same kernel. -/
theorem weights_of_box (β : Kernel (V → V → Bool) (V → Bool)) [IsMarkovKernel β]
    (h : BoxNoSig sees β) : R6.H6L.Extend.FullBox sees (toW β) ∧ ofW (toW β) = β :=
  ⟨(boxNoSig_iff β).1 h, ofW_toW β⟩

/-- The two forms of a full box in round 5, a kernel on report arrays and a measure for each joint
view, give the same restrictions to true colourings. -/
theorem box_iff_views (κ : Kernel (V → Bool) (V → Bool)) :
    (∃ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β ∧ BoxNoSig sees β ∧
        onColours β = κ) ↔
    ∃ P : (∀ j, View sees j) → Measure (V → Bool), (∀ a, IsProbabilityMeasure (P a)) ∧
      FullNoSig sees P ∧ ∀ x, P (view sees x) = κ x := by
  constructor
  · rintro ⟨β, _, hβ, e⟩
    let rep : (∀ j, View sees j) → V → V → Bool :=
      fun a j i => if h : sees j i then a j ⟨i, h⟩ else false
    refine ⟨fun a => β (rep a), fun a => inferInstance, fun F a b hab => ?_, fun x => ?_⟩
    · refine hβ F _ _ fun j hj i hs => ?_
      simp only [rep, dite_eq_left hs, hab j hj]
    · have h := hβ univ (rep (view sees x)) (fun _ => x) fun j _ i hs => by
        simp only [rep, dite_eq_left hs, view]
      have inv : ∀ μ : Measure (V → Bool), (μ.map (univ : Finset V).restrict).map
          (fun d v => d ⟨v, Finset.mem_univ v⟩) = μ := fun μ => by
        rw [Measure.map_map Measurable.of_discrete (R3.H3.measurable_restr _)]
        exact Measure.map_id
      have h' := congrArg (fun m => m.map fun d v => d ⟨v, Finset.mem_univ v⟩) h
      simp only [inv] at h'
      rw [← e, onColours_apply]
      exact h'
  · rintro ⟨P, hP, hN, hx⟩
    let β : Kernel (V → V → Bool) (V → Bool) :=
      ⟨fun y => P fun j i => y j i.1, Measurable.of_discrete⟩
    refine ⟨β, ⟨fun y => hP _⟩, fun F y y' hy => ?_, ?_⟩
    · exact hN F _ _ fun j hj => funext fun i => hy j hj i.1 i.2
    · ext1 x
      rw [onColours_apply]
      exact hx x

/-! ## Extension -/

/-- Every Markov no-signalling model on true colourings is the restriction of a Markov
no-signalling full box. -/
def KernelExtends {V : Type*} (sees : V → V → Prop) : Prop :=
  ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → R3.H3.NoSig sees κ →
    ∃ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β ∧ BoxNoSig sees β ∧ onColours β = κ

/-- **The two notions of extension agree** for finitely many players. -/
theorem extendable_iff_kernel (sees : V → V → Prop) :
    R6.H6L.Extend.Extendable sees ↔ KernelExtends sees := by
  constructor
  · intro h κ _ hκ
    obtain ⟨P, hP, hr⟩ := h (toW κ) ((noSig_iff κ).1 hκ)
    obtain ⟨hm, hb, -⟩ := box_of_weights P hP
    refine ⟨ofW P, hm, hb, ?_⟩
    ext1 x
    rw [onColours_apply]
    change ofM (P fun _ => x) = κ x
    rw [show P (fun _ => x) = fun g => (κ x).real {g} from funext (hr x), ofM_real_self]
  · intro h w hw
    obtain ⟨hm, hk, e⟩ := model_of_weights w hw
    obtain ⟨β, _, hβ, hr⟩ := h (ofW w) hm hk
    refine ⟨toW β, (boxNoSig_iff β).1 hβ, fun x g => ?_⟩
    have : β (fun _ => x) = ofW w x := by rw [← onColours_apply, hr]
    change (β fun _ => x).real {g} = w x g
    rw [this]
    exact congrFun (congrFun e x) g

/-- **The same with the view form of a full box**, one measure for each joint view. -/
theorem extendable_iff_views (sees : V → V → Prop) :
    R6.H6L.Extend.Extendable sees ↔
      ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → R3.H3.NoSig sees κ →
        ∃ P : (∀ j, View sees j) → Measure (V → Bool), (∀ a, IsProbabilityMeasure (P a)) ∧
          FullNoSig sees P ∧ ∀ x, P (view sees x) = κ x := by
  rw [extendable_iff_kernel]
  exact forall_congr' fun κ => imp_congr_right fun _ => imp_congr_right fun _ => box_iff_views κ

/-- **The extension criterion for Markov kernels**: no `ObsA` and no `ObsB`. -/
theorem kernel_extends_iff_no_obstruction (sees : V → V → Prop) :
    KernelExtends sees ↔ ¬ ObsA sees ∧ ¬ ObsB sees :=
  (extendable_iff_kernel sees).symm.trans (R6.H6L.Extend.extendable_iff_no_obstruction sees)

/-- **The extension criterion for Markov kernels**: disjoint views or cored views. -/
theorem kernel_extends_iff_apart_or_cored (sees : V → V → Prop) :
    KernelExtends sees ↔ Apart sees ∨ Cored sees :=
  (extendable_iff_kernel sees).symm.trans (R6.H6L.Extend.extendable_iff_apart_or_cored sees)

/-! ## Known cases -/

/-- Two players who see nothing. -/
def blind2 (_ _ : Fin 2) : Prop := False

/-- Players `0, 1` see hat `2`, which player `2` does not see; player `2` sees hat `3`. -/
def pat4 (j i : Fin 4) : Prop := (j = 0 ∧ i = 2) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3)

instance : DecidableRel pat4 := fun j i => by unfold pat4; infer_instance

lemma blind2_apart : Apart blind2 := fun _ _ _ _ h => h.elim

lemma pat4_obsA : ObsA pat4 := ⟨0, 1, 2, 2, 3, by decide⟩

lemma blind2_noSig (x : Fin 2 → Bool) :
    R3.H3.NoSig blind2 (Kernel.const (Fin 2 → Bool) (Measure.dirac x)) := fun _ _ _ _ => rfl

/-- The translation applies to a concrete kernel. -/
theorem noSig_iff_instance :
    R6.H6L.Extend.NoSig blind2
      (toW (Kernel.const (Fin 2 → Bool) (Measure.dirac fun _ : Fin 2 => false))) :=
  (noSig_iff _).1 (blind2_noSig _)

theorem noSig_iff_nonvacuous :
    ∃ κ : Kernel (Fin 2 → Bool) (Fin 2 → Bool), IsMarkovKernel κ ∧ R3.H3.NoSig blind2 κ :=
  ⟨Kernel.const _ (Measure.dirac fun _ => false), inferInstance, blind2_noSig _⟩

theorem model_of_weights_nonvacuous :
    ∃ w : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ, R6.H6L.Extend.NoSig blind2 w :=
  ⟨_, noSig_iff_instance⟩

theorem model_of_weights_instance :
    IsMarkovKernel (ofW (toW (Kernel.const (Fin 2 → Bool)
      (Measure.dirac fun _ : Fin 2 => false)))) :=
  (model_of_weights _ noSig_iff_instance).1

theorem boxNoSig_iff_nonvacuous :
    ∃ β : Kernel (Fin 2 → Fin 2 → Bool) (Fin 2 → Bool), IsMarkovKernel β ∧ BoxNoSig blind2 β :=
  ⟨Kernel.const _ (Measure.dirac fun _ => false), inferInstance, fun _ _ _ _ => rfl⟩

theorem boxNoSig_iff_instance :
    R6.H6L.Extend.FullBox blind2 (toW (Kernel.const (Fin 2 → Fin 2 → Bool)
      (Measure.dirac fun _ : Fin 2 => false))) :=
  (boxNoSig_iff _).1 fun _ _ _ _ => rfl

theorem box_of_weights_nonvacuous :
    ∃ P : (Fin 2 → Fin 2 → Bool) → (Fin 2 → Bool) → ℝ, R6.H6L.Extend.FullBox blind2 P :=
  ⟨_, boxNoSig_iff_instance⟩

theorem box_of_weights_instance :
    IsMarkovKernel (ofW (toW (Kernel.const (Fin 2 → Fin 2 → Bool)
      (Measure.dirac fun _ : Fin 2 => false)))) :=
  (box_of_weights _ boxNoSig_iff_instance).1

theorem weights_of_model_nonvacuous :
    ∃ κ : Kernel (Fin 2 → Bool) (Fin 2 → Bool), IsMarkovKernel κ ∧ R3.H3.NoSig blind2 κ :=
  noSig_iff_nonvacuous

theorem weights_of_model_instance :
    R6.H6L.Extend.NoSig blind2
      (toW (Kernel.const (Fin 2 → Bool) (Measure.dirac fun _ : Fin 2 => false))) :=
  (weights_of_model _ (blind2_noSig _)).1

theorem weights_of_box_nonvacuous :
    ∃ β : Kernel (Fin 2 → Fin 2 → Bool) (Fin 2 → Bool), IsMarkovKernel β ∧ BoxNoSig blind2 β :=
  boxNoSig_iff_nonvacuous

theorem weights_of_box_instance :
    R6.H6L.Extend.FullBox blind2 (toW (Kernel.const (Fin 2 → Fin 2 → Bool)
      (Measure.dirac fun _ : Fin 2 => false))) :=
  (weights_of_box _ fun _ _ _ _ => rfl).1

/-- Players who see nothing: every kernel model extends. -/
theorem extendable_iff_kernel_instance : KernelExtends blind2 :=
  (extendable_iff_kernel blind2).1
    ((R6.H6L.Extend.extendable_iff_apart_or_cored blind2).2 (Or.inl blind2_apart))

/-- The first pattern: some kernel model on four players has no full box. -/
theorem kernel_extends_iff_no_obstruction_instance : ¬ KernelExtends pat4 := fun h =>
  ((kernel_extends_iff_no_obstruction pat4).1 h).1 pat4_obsA

theorem extendable_iff_views_instance : ¬ R6.H6L.Extend.Extendable pat4 := fun h =>
  kernel_extends_iff_no_obstruction_instance fun κ m n =>
    (box_iff_views κ).2 ((extendable_iff_views pat4).1 h κ m n)

theorem kernel_extends_iff_apart_or_cored_instance : KernelExtends blind2 :=
  (kernel_extends_iff_apart_or_cored blind2).2 (Or.inl blind2_apart)

theorem box_iff_views_instance :
    ∃ P : (∀ j, View blind2 j) → Measure (Fin 2 → Bool), (∀ a, IsProbabilityMeasure (P a)) ∧
      FullNoSig blind2 P ∧ ∀ x, P (view blind2 x) =
        Kernel.const (Fin 2 → Bool) (Measure.dirac fun _ : Fin 2 => false) x :=
  (box_iff_views _).1 (extendable_iff_kernel_instance _ inferInstance (blind2_noSig _))

end R8.H8A.Bridge

#print axioms R8.H8A.Bridge.noSig_iff
#print axioms R8.H8A.Bridge.model_of_weights
#print axioms R8.H8A.Bridge.weights_of_model
#print axioms R8.H8A.Bridge.boxNoSig_iff
#print axioms R8.H8A.Bridge.box_of_weights
#print axioms R8.H8A.Bridge.weights_of_box
#print axioms R8.H8A.Bridge.box_iff_views
#print axioms R8.H8A.Bridge.extendable_iff_kernel
#print axioms R8.H8A.Bridge.extendable_iff_views
#print axioms R8.H8A.Bridge.kernel_extends_iff_no_obstruction
#print axioms R8.H8A.Bridge.kernel_extends_iff_apart_or_cored
#print axioms R8.H8A.Bridge.noSig_iff_instance
#print axioms R8.H8A.Bridge.noSig_iff_nonvacuous
#print axioms R8.H8A.Bridge.model_of_weights_nonvacuous
#print axioms R8.H8A.Bridge.model_of_weights_instance
#print axioms R8.H8A.Bridge.boxNoSig_iff_nonvacuous
#print axioms R8.H8A.Bridge.boxNoSig_iff_instance
#print axioms R8.H8A.Bridge.box_of_weights_nonvacuous
#print axioms R8.H8A.Bridge.box_of_weights_instance
#print axioms R8.H8A.Bridge.weights_of_model_nonvacuous
#print axioms R8.H8A.Bridge.weights_of_model_instance
#print axioms R8.H8A.Bridge.weights_of_box_nonvacuous
#print axioms R8.H8A.Bridge.weights_of_box_instance
#print axioms R8.H8A.Bridge.extendable_iff_kernel_instance
#print axioms R8.H8A.Bridge.kernel_extends_iff_no_obstruction_instance
#print axioms R8.H8A.Bridge.extendable_iff_views_instance
#print axioms R8.H8A.Bridge.kernel_extends_iff_apart_or_cored_instance
#print axioms R8.H8A.Bridge.box_iff_views_instance
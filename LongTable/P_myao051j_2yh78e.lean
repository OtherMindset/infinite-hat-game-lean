import LongTable.P_myany8zn_wxdjxa
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The extension criterion for countably many players, for families of laws

For a countable set of players, every no-signalling family of probability laws on true colourings
extends to a no-signalling family of laws on reports if and only if neither of the patterns
`ObsA`, `ObsB` occurs. Nothing is asked of the dependence on the hats or on the reports, and
nothing about it is concluded.

Proof: finitely many players and finitely many reports see the hats only through finitely many
classes of hats, so the finite theorem gives a box for them (`finite_step`); the space of all
families of probability laws is compact, so the constraints can be met all at once.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace R8.H8D.Family

open R8.H8D.Count R6.H6L

variable {V : Type*} {sees : V → V → Prop}

/-- The class of a hat for finitely many players `F0` and reports `Y0`: its colours in the
reports, and who sees it. -/
abbrev Cls (F0 : Finset V) (Y0 : Finset (V → V → Bool)) : Type _ := (Y0 → F0 → Bool) × (F0 → Prop)

/-- **Finitely many constraints.** For finitely many players `F0` and reports `Y0` there are laws
that are no-signalling among `Y0` on subsets of `F0` and return `κ` there. -/
lemma finite_step (hA : ¬ Count.ObsA sees) (hB : ¬ Count.ObsB sees)
    (κ : (V → Bool) → Measure (V → Bool)) (h1 : ∀ x, IsProbabilityMeasure (κ x))
    (hκ : Count.NoSig sees κ) (F0 : Finset V) (Y0 : Finset (V → V → Bool)) :
    ∃ P : (V → V → Bool) → Measure (V → Bool), (∀ y, IsProbabilityMeasure (P y)) ∧
      (∀ F ⊆ F0, ∀ y ∈ Y0, ∀ y' ∈ Y0, (∀ j ∈ F, ∀ i, sees j i → y j i = y' j i) →
        ∀ g, P y (cyl F g) = P y' (cyl F g)) ∧
      ∀ x, (fun _ => x) ∈ Y0 → ∀ F ⊆ F0, ∀ g, P (fun _ => x) (cyl F g) = κ x (cyl F g) := by
  let c : V → Cls F0 Y0 := fun i => (fun y j => y.1 j.1 i, fun j => sees j.1 i)
  let sW : F0 ⊕ Cls F0 Y0 → F0 ⊕ Cls F0 Y0 → Prop := fun w w' =>
    ∃ (j : F0) (i : V), w = .inl j ∧ w' = .inr (c i) ∧ sees j i
  have s1 : ∀ (j : F0) i, sW (.inl j) (.inr (c i)) ↔ sees j i := by
    intro j i
    constructor
    · rintro ⟨j', i', h, h', hs⟩
      rw [Sum.inl.inj h]
      exact (congrFun (congrArg Prod.snd (Sum.inr.inj h')) j').mpr hs
    · exact fun h => ⟨j, i, rfl, rfl, h⟩
  have sl : ∀ {w w'}, sW w w' → ∃ j, w = .inl j := by
    rintro _ _ ⟨j, _, h, _⟩; exact ⟨j, h⟩
  have sr : ∀ {w w'}, sW w w' → ∃ i, w' = .inr (c i) := by
    rintro _ _ ⟨_, i, _, h, _⟩; exact ⟨i, h⟩
  have ext := (ExtendReader.extendable_iff_no_obstruction sW).2 ⟨by
    rintro ⟨i, j, k, p, q, hn, a1, a2, a3, a4, a5, a6⟩
    obtain ⟨i, rfl⟩ := sl a1
    obtain ⟨p, rfl⟩ := sr a1
    obtain ⟨j, rfl⟩ := sl a2
    obtain ⟨k, rfl⟩ := sl a4
    obtain ⟨q, rfl⟩ := sr a4
    rw [s1] at a1 a2 a3 a4 a5 a6
    exact hA ⟨i, j, k, p, q, fun e => hn (congrArg _ (Subtype.ext e)), a1, a2, a3, a4, a5, a6⟩, by
    rintro ⟨z, a, b, p, q, a1, a2, a3, a4, a5, a6⟩
    obtain ⟨z, rfl⟩ := sl a1
    obtain ⟨p, rfl⟩ := sr a1
    obtain ⟨a, rfl⟩ := sl a2
    obtain ⟨b, rfl⟩ := sl a5
    obtain ⟨q, rfl⟩ := sr a4
    rw [s1] at a1 a2 a3 a4 a5 a6
    exact hB ⟨z, a, b, p, q, a1, a2, a3, a4, a5, a6⟩⟩
  -- the model on classes of hats
  let ψ : (V → Bool) → F0 ⊕ Cls F0 Y0 → Bool := fun h => Sum.elim (fun j => h j.1) fun _ => false
  have mψ : Measurable ψ := Measurable.of_eval fun w => by
    cases w with
    | inl j => exact measurable_pi_apply j.1
    | inr k => exact measurable_const
  let pull : (F0 ⊕ Cls F0 Y0 → Bool) → V → Bool := fun x i => x (.inr (c i))
  let κ' : (F0 ⊕ Cls F0 Y0 → Bool) → (F0 ⊕ Cls F0 Y0 → Bool) → ℝ := fun x g => (κ (pull x)).real (ψ ⁻¹' {g})
  have hκ' : ExtendReader.NoSig sW κ' := by
    refine ⟨fun x => isLaw_real _ mψ, fun F' x x' hx g => ?_⟩
    simp only [κ']
    rw [marg_real _ mψ, marg_real _ mψ]
    let F : Finset V := (Finset.univ.filter fun j : F0 => Sum.inl j ∈ F').map
      (Function.Embedding.subtype _)
    have mF : ∀ j : F0, Sum.inl j ∈ F' → j.1 ∈ F := fun j hj =>
      Finset.mem_map.2 ⟨j, by simpa using hj, rfl⟩
    let S : Set (F → Bool) := {a | (∀ (j : F0) (hj : Sum.inl j ∈ F'),
      a ⟨j.1, mF j hj⟩ = g (.inl j)) ∧ ∀ k : Cls F0 Y0, Sum.inr k ∈ F' → false = g (.inr k)}
    have e : {h : V → Bool | ∀ w ∈ F', ψ h w = g w} = F.restrict ⁻¹' S := by
      ext h
      constructor
      · exact fun H => ⟨fun j hj => H _ hj, fun k hk => H _ hk⟩
      · rintro ⟨H1, H2⟩ (j | k) hw
        · exact H1 j hw
        · exact H2 k hw
    have mS : MeasurableSet S := (Set.toFinite S).measurableSet
    rw [e, measureReal_def, measureReal_def, ← Measure.map_apply (measurable_restr F) mS,
      ← Measure.map_apply (measurable_restr F) mS]
    congr 2
    refine hκ F _ _ fun j hj i hi => ?_
    obtain ⟨j, hj', rfl⟩ := Finset.mem_map.1 hj
    exact hx (.inl j) (Finset.mem_filter.1 hj').2 _ ((s1 j i).2 hi)
  obtain ⟨P', hP', hext⟩ := ext κ' hκ'
  -- back to the players of `F0`
  let rep : (V → V → Bool) → F0 ⊕ Cls F0 Y0 → F0 ⊕ Cls F0 Y0 → Bool := fun y w w' =>
    if hy : y ∈ Y0 then Sum.elim (fun j => Sum.elim (fun _ => false) (fun k => k.1 ⟨y, hy⟩ j) w')
      (fun _ => false) w else false
  have rep1 : ∀ y ∈ Y0, ∀ (j : F0) i, rep y (.inl j) (.inr (c i)) = y j i := fun y hy j i => by
    simp [rep, hy, c]
  let φ : (F0 ⊕ Cls F0 Y0 → Bool) → V → Bool := fun g v => if h : v ∈ F0 then g (.inl ⟨v, h⟩) else false
  let up : Finset V → Finset (F0 ⊕ Cls F0 Y0) := fun F =>
    Finset.univ.filter fun w => ∃ j : F0, w = .inl j ∧ j.1 ∈ F
  let gu : (V → Bool) → F0 ⊕ Cls F0 Y0 → Bool := fun g => Sum.elim (fun j => g j.1) fun _ => false
  have ev : ∀ F ⊆ F0, ∀ (g : V → Bool) (h : F0 ⊕ Cls F0 Y0 → Bool),
      φ h ∈ cyl F g ↔ ∀ w ∈ up F, h w = gu g w := by
    intro F hF g h
    constructor
    · intro H w hw
      obtain ⟨j, rfl, hj⟩ := (Finset.mem_filter.1 hw).2
      simpa [φ, gu] using H j.1 hj
    · intro H j hj
      have := H (.inl ⟨j, hF hj⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, rfl, hj⟩)
      simpa [φ, gu, hF hj] using this
  have val : ∀ F ⊆ F0, ∀ y g, ofLaw (P' (rep y)) φ (cyl F g)
      = ENNReal.ofReal (ExtendReader.marg (up F) (P' (rep y)) (gu g)) := by
    intro F hF y g
    rw [ofLaw_apply (hP'.1 _).1 _ (measurableSet_cyl F g), ExtendReader.marg, Finset.sum_filter]
    congr 1
    exact Finset.sum_congr rfl fun h _ => by simp only [ev F hF g h]; congr
  refine ⟨fun y => ofLaw (P' (rep y)) φ, fun y => ofLaw_prob (hP'.1 _) φ, ?_, ?_⟩
  · intro F hF y hy y' hy' hyy g
    simp only [val F hF]
    rw [hP'.2 (up F) (rep y) (rep y') fun w hw w' hs => ?_]
    obtain ⟨j, rfl, hj⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨i, rfl⟩ := sr hs
    rw [rep1 y hy, rep1 y' hy', hyy j hj i ((s1 j i).1 hs)]
  · intro x hx F hF g
    let x' : F0 ⊕ Cls F0 Y0 → Bool := Sum.elim (fun _ => false) fun k => decide (∃ i, c i = k ∧ x i = true)
    have hx' : ∀ (_ : F0) i, x' (.inr (c i)) = x i := by
      intro j i
      have : ∀ i', c i' = c i → x i' = x i := fun i' h =>
        congrFun (congrFun (congrArg Prod.fst h) ⟨_, hx⟩) j
      simp only [x', Sum.elim_inr]
      cases hi : x i
      · simp only [decide_eq_false_iff_not]
        rintro ⟨i', h, h'⟩
        rw [this i' h, hi] at h'
        exact absurd h' (by decide)
      · simpa using ⟨i, rfl, hi⟩
    have e1 : ExtendReader.marg (up F) (P' (rep fun _ => x)) (gu g)
        = ExtendReader.marg (up F) (κ' x') (gu g) := by
      rw [hP'.2 (up F) _ (fun _ => x') fun w hw w' hs => ?_]
      · congr 1; exact funext fun h => hext x' h
      obtain ⟨j, rfl, hj⟩ := (Finset.mem_filter.1 hw).2
      obtain ⟨i, rfl⟩ := sr hs
      rw [rep1 _ hx, hx' j]
    have e2 : {h : V → Bool | ∀ w ∈ up F, ψ h w = gu g w} = cyl F g := by
      ext h
      constructor
      · intro H j hj
        exact H (.inl ⟨j, hF hj⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, rfl, hj⟩)
      · intro H w hw
        obtain ⟨j, rfl, hj⟩ := (Finset.mem_filter.1 hw).2
        exact H j.1 hj
    simp only [val F hF, e1, κ']
    rw [marg_real _ mψ, e2, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact (map_restrict_eq_iff _ _ _).1 (hκ F _ _ fun j hj i _ => hx' ⟨j, hF hj⟩ i) g

/-! ## Compactness -/

lemma isClopen_cyl (F : Finset V) (g : V → Bool) : IsClopen (cyl F g) := by
  have : cyl F g = ⋂ j ∈ F, (fun h : V → Bool => h j) ⁻¹' {g j} := by ext h; simp [cyl]
  rw [this]
  exact isClopen_biInter_finset fun j _ => (isClopen_discrete _).preimage (continuous_apply j)

lemma continuous_cyl [Countable V] (y : V → V → Bool) (F : Finset V) (g : V → Bool) :
    Continuous fun P : (V → V → Bool) → ProbabilityMeasure (V → Bool) =>
      (P y : Measure (V → Bool)) (cyl F g) :=
  continuous_iff_continuousAt.2 fun P =>
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      ((continuous_apply y).tendsto P) (by simp [isClopen_cyl F g])

/-- **Sufficiency, for families.** Countably many players, neither pattern: every no-signalling
family of laws on true colourings extends to a no-signalling family of laws on reports. -/
theorem family_extends [Countable V] (hA : ¬ Count.ObsA sees) (hB : ¬ Count.ObsB sees)
    (κ : (V → Bool) → Measure (V → Bool)) (h1 : ∀ x, IsProbabilityMeasure (κ x))
    (hκ : Count.NoSig sees κ) : ∃ P, Extends sees P κ := by
  let T : Finset V × Finset (V → V → Bool) →
      Set ((V → V → Bool) → ProbabilityMeasure (V → Bool)) := fun q =>
    {P | (∀ F ⊆ q.1, ∀ y ∈ q.2, ∀ y' ∈ q.2, (∀ j ∈ F, ∀ i, sees j i → y j i = y' j i) →
        ∀ g, (P y : Measure (V → Bool)) (cyl F g) = (P y' : Measure (V → Bool)) (cyl F g)) ∧
      ∀ x, (fun _ => x) ∈ q.2 → ∀ F ⊆ q.1, ∀ g,
        (P fun _ => x : Measure (V → Bool)) (cyl F g) = κ x (cyl F g)}
  have mono : ∀ q q', q ≤ q' → T q' ⊆ T q := fun q q' h P hP =>
    ⟨fun F hF y hy y' hy' => hP.1 F (hF.trans h.1) y (h.2 hy) y' (h.2 hy'),
      fun x hx F hF => hP.2 x (h.2 hx) F (hF.trans h.1)⟩
  have cl : ∀ q, IsClosed (T q) := by
    intro q
    have e : T q = (⋂ F ∈ {F | F ⊆ q.1}, ⋂ y ∈ q.2, ⋂ y' ∈ q.2,
        ⋂ (_ : ∀ j ∈ F, ∀ i, sees j i → y j i = y' j i), ⋂ g,
          {P | (P y : Measure (V → Bool)) (cyl F g) = (P y' : Measure (V → Bool)) (cyl F g)}) ∩
        ⋂ x, ⋂ (_ : (fun _ => x) ∈ q.2), ⋂ F ∈ {F | F ⊆ q.1}, ⋂ g,
          {P | (P fun _ => x : Measure (V → Bool)) (cyl F g) = κ x (cyl F g)} := by
      ext P; simp [T]
    rw [e]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_biInter fun F _ => isClosed_biInter fun y _ => isClosed_biInter fun y' _ =>
        isClosed_iInter fun _ => isClosed_iInter fun g =>
          isClosed_eq (continuous_cyl y F g) (continuous_cyl y' F g)
    · exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_biInter fun F _ =>
        isClosed_iInter fun g => isClosed_eq (continuous_cyl _ F g) continuous_const
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
    (fun q q' => ⟨q ⊔ q', mono _ _ le_sup_left, mono _ _ le_sup_right⟩)
    (fun q => by
      obtain ⟨P, p1, p2, p3⟩ := finite_step hA hB κ h1 hκ q.1 q.2
      exact ⟨fun y => ⟨P y, p1 y⟩, p2, p3⟩)
    (fun q => (cl q).isCompact) cl
  have hP := fun q => Set.mem_iInter.1 hP q
  refine ⟨fun y => P y, fun y => inferInstance, fun F y y' hy => ?_, fun x => ?_⟩
  · exact (map_restrict_eq_iff _ _ _).2 fun g =>
      (hP (F, {y, y'})).1 F subset_rfl y (by simp) y' (by simp) hy g
  · have := h1 x
    exact ext_restrict fun F => (map_restrict_eq_iff _ _ _).2 fun g =>
      (hP (F, {fun _ => x})).2 x (by simp) F subset_rfl g

/-- **The criterion for families of laws, countably many players.** -/
theorem family_extendable_iff [Countable V] (sees : V → V → Prop) :
    (∀ κ : (V → Bool) → Measure (V → Bool), (∀ x, IsProbabilityMeasure (κ x)) →
      Count.NoSig sees κ → ∃ P, Extends sees P κ) ↔
    ¬ Count.ObsA sees ∧ ¬ Count.ObsB sees := by
  refine ⟨fun H => not_or.1 fun h => ?_, fun h => family_extends h.1 h.2⟩
  obtain ⟨κ, m, n, hn⟩ := exists_kernel_without_box h
  obtain ⟨P, hP⟩ := H κ (fun x => inferInstance) n
  exact hn P hP

/-- **Every Markov kernel extends to a family of laws under the same criterion.** Whether the
family can be chosen measurable in the reports is not decided here. -/
theorem kernel_family_extendable_iff [Countable V] (sees : V → V → Prop) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → Count.NoSig sees κ →
      ∃ P, Extends sees P κ) ↔ Count.Apart sees ∨ Count.Cored sees := by
  rw [← no_obstruction_iff]
  refine ⟨fun H => not_or.1 fun h => ?_, fun h κ _ => family_extends h.1 h.2 κ inferInstance⟩
  obtain ⟨κ, m, n, hn⟩ := exists_kernel_without_box h
  obtain ⟨P, hP⟩ := H κ m n
  exact hn P hP

/-- The infinite hat game: player `j` sees every later hat. Every no-signalling family extends. -/
theorem family_extendable_iff_instance :
    ∀ κ : (ℕ → Bool) → Measure (ℕ → Bool), (∀ x, IsProbabilityMeasure (κ x)) →
      Count.NoSig (fun j i : ℕ => j < i) κ → ∃ P, Extends (fun j i : ℕ => j < i) P κ :=
  (family_extendable_iff _).2 ⟨fun ⟨i, j, k, p, q, _, h1, h2, h3, h4, h5, h6⟩ => by omega,
    fun ⟨z, a, b, p, q, h1, h2, h3, h4, h5, h6⟩ => by omega⟩

/-- A relation on infinitely many players that fails the criterion. -/
theorem kernel_family_extendable_iff_instance :
    ¬ (Count.Apart seesEx ∨ Count.Cored seesEx) := by
  rw [← kernel_family_extendable_iff]
  intro H
  obtain ⟨κ, m, n, hn⟩ := exists_kernel_without_box_instance
  obtain ⟨P, hP⟩ := H κ m n
  exact hn P hP

end R8.H8D.Family

#print axioms R8.H8D.Family.finite_step
#print axioms R8.H8D.Family.family_extends
#print axioms R8.H8D.Family.family_extendable_iff
#print axioms R8.H8D.Family.kernel_family_extendable_iff
#print axioms R8.H8D.Family.family_extendable_iff_instance
#print axioms R8.H8D.Family.kernel_family_extendable_iff_instance
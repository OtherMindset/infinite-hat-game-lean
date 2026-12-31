import LongTable.P_mya3wjay_3x8x4v
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Real

/-!
# Extending no-signalling models to full boxes: any set of players

`V` is any set of players; `sees j i` says that `j` sees the hat of `i`. A model gives a
probability law of the joint guess for every colouring, a full box for every family of reports.

* If one of the two three-player patterns `ObsA`, `ObsB` occurs, then some Markov kernel on true
  colourings extends to no full box at all, not even to one that is not measurable in the reports.
* If no hat is seen by two players, every model extends, and a Markov kernel extends to a kernel.
* The absence of both patterns is equivalent to `Apart` or `Cored`, for any set of players.

The finite theorem is imported.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace R8.H8D.Count

variable {V : Type*}

/-- `κ` gives a law of the joint guess for every colouring; the law of the guesses of a finite set
`F` of players depends only on the hats seen by members of `F`. -/
def NoSig (sees : V → V → Prop) (κ : (V → Bool) → Measure (V → Bool)) : Prop :=
  ∀ (F : Finset V) (x y : V → Bool), (∀ j ∈ F, ∀ i, sees j i → x i = y i) →
    (κ x).map F.restrict = (κ y).map F.restrict

/-- The same for a box: `y j i` is the colour of hat `i` reported to player `j`. -/
def BoxNoSig (sees : V → V → Prop) (P : (V → V → Bool) → Measure (V → Bool)) : Prop :=
  ∀ (F : Finset V) (y y' : V → V → Bool), (∀ j ∈ F, ∀ i, sees j i → y j i = y' j i) →
    (P y).map F.restrict = (P y').map F.restrict

/-- The box `P` is a no-signalling family of probability laws that returns `κ` on true reports. -/
def Extends (sees : V → V → Prop) (P : (V → V → Bool) → Measure (V → Bool))
    (κ : (V → Bool) → Measure (V → Bool)) : Prop :=
  (∀ y, IsProbabilityMeasure (P y)) ∧ BoxNoSig sees P ∧ ∀ x, P (fun _ => x) = κ x

/-- Two players share a hat that a third does not see, and the third sees a hat neither sees. -/
def ObsA (sees : V → V → Prop) : Prop := ∃ i j k p q, i ≠ j ∧ sees i p ∧ sees j p ∧ ¬ sees k p ∧
  sees k q ∧ ¬ sees i q ∧ ¬ sees j q

/-- One player `z` sees a hat of `a` that `b` misses and a hat of `b` that `a` misses. -/
def ObsB (sees : V → V → Prop) : Prop := ∃ z a b p q, sees z p ∧ sees a p ∧ ¬ sees b p ∧
  sees z q ∧ sees b q ∧ ¬ sees a q

/-- No hat is seen by two players. -/
def Apart (sees : V → V → Prop) : Prop := ∀ j k, j ≠ k → ∀ i, sees j i → ¬ sees k i

/-- There is a set `C` of hats such that each player sees only hats in `C` or sees all of `C`;
the players of the first kind see nested sets; two other players share no hat outside `C`. -/
def Cored (sees : V → V → Prop) : Prop := ∃ C : V → Prop,
  (∀ k, (∀ i, sees k i → C i) ∨ (∀ i, C i → sees k i)) ∧
  (∀ k l, (∀ i, sees k i → C i) → (∀ i, sees l i → C i) →
    (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i)) ∧
  (∀ k l, k ≠ l → ¬ (∀ i, sees k i → C i) → ¬ (∀ i, sees l i → C i) →
    ∀ i, sees k i → sees l i → C i)

/-! ## Laws and finite marginals -/

/-- The guesses that agree with `g` on `F`. -/
def cyl (F : Finset V) (g : V → Bool) : Set (V → Bool) := {h | ∀ j ∈ F, h j = g j}

lemma measurableSet_cyl (F : Finset V) (g : V → Bool) : MeasurableSet (cyl F g) := by
  have : cyl F g = ⋂ j ∈ F, (fun h : V → Bool => h j) ⁻¹' {g j} := by ext h; simp [cyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => measurable_pi_apply j (measurableSet_singleton _)

lemma measurable_restr (F : Finset V) : Measurable (F.restrict : (V → Bool) → _) :=
  Measurable.of_eval fun k => measurable_pi_apply k.1

/-- Two laws have the same marginal on `F` when they give the same mass to each pattern on `F`. -/
lemma map_restrict_eq_iff (F : Finset V) (μ ν : Measure (V → Bool)) :
    μ.map F.restrict = ν.map F.restrict ↔ ∀ g, μ (cyl F g) = ν (cyl F g) := by
  have pre : ∀ g : V → Bool, F.restrict ⁻¹' ({F.restrict g} : Set (F → Bool)) = cyl F g := by
    intro g; ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, cyl, Set.mem_ofPred_eq, funext_iff,
      Finset.restrict]
    exact ⟨fun H j hj => H ⟨j, hj⟩, fun H j => H j.1 j.2⟩
  constructor
  · intro h g
    rw [← pre, ← Measure.map_apply (measurable_restr F) (measurableSet_singleton _), h,
      Measure.map_apply (measurable_restr F) (measurableSet_singleton _)]
  · intro h
    refine Measure.ext_of_singleton fun c => ?_
    have : c = F.restrict (fun j => if hj : j ∈ F then c ⟨j, hj⟩ else false) := by
      funext j; simp [Finset.restrict]
    rw [this, Measure.map_apply (measurable_restr F) (measurableSet_singleton _),
      Measure.map_apply (measurable_restr F) (measurableSet_singleton _), pre, h]

/-- A probability law of joint guesses is determined by its finite marginals. -/
lemma ext_restrict {μ ν : Measure (V → Bool)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ F : Finset V, μ.map F.restrict = ν.map F.restrict) : μ = ν := by
  have : ∀ F : Finset V, IsProbabilityMeasure (ν.map F.restrict) := fun F =>
    (Measure.isProbabilityMeasure_map_iff (measurable_restr F).aemeasurable).2 inferInstance
  exact IsProjectiveLimit.unique (P := fun F : Finset V => ν.map F.restrict) h fun F => rfl

section Finite

variable {W : Type*} [Fintype W]

/-- The law of `φ g` when `g` has the weights `p`. -/
noncomputable def ofLaw (p : (W → Bool) → ℝ) (φ : (W → Bool) → V → Bool) : Measure (V → Bool) :=
  ∑ g, ENNReal.ofReal (p g) • Measure.dirac (φ g)

lemma ofLaw_apply {p : (W → Bool) → ℝ} (hp : ∀ g, 0 ≤ p g) (φ : (W → Bool) → V → Bool)
    {S : Set (V → Bool)} (hS : MeasurableSet S) :
    ofLaw p φ S = ENNReal.ofReal (∑ g, if φ g ∈ S then p g else 0) := by
  rw [ofLaw, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg fun g _ => by
    split_ifs
    · exact hp g
    · exact le_rfl]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases h : φ g ∈ S <;> simp [h]

lemma ofLaw_prob {p : (W → Bool) → ℝ} (hp : R6.H6L.ExtendReader.IsLaw p)
    (φ : (W → Bool) → V → Bool) : IsProbabilityMeasure (ofLaw p φ) :=
  ⟨by rw [ofLaw_apply hp.1 φ .univ]; simp [hp.2]⟩

/-- Finite marginals of the image of a law under a map to finitely many coordinates. -/
lemma marg_real (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] {ψ : (V → Bool) → W → Bool}
    (hψ : Measurable ψ) (F : Finset W) (g : W → Bool) :
    R6.H6L.ExtendReader.marg F (fun g => μ.real (ψ ⁻¹' {g})) g
      = μ.real {h | ∀ j ∈ F, ψ h j = g j} := by
  rw [R6.H6L.ExtendReader.marg,
    sum_measureReal_preimage_singleton _ fun y _ => hψ (measurableSet_singleton y)]
  congr 1
  ext h; simp

lemma isLaw_real (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] {ψ : (V → Bool) → W → Bool}
    (hψ : Measurable ψ) : R6.H6L.ExtendReader.IsLaw fun g => μ.real (ψ ⁻¹' {g}) := by
  refine ⟨fun g => measureReal_nonneg, ?_⟩
  have := marg_real μ hψ ∅ fun _ => false
  simpa [R6.H6L.ExtendReader.marg] using this

end Finite

/-! ## A finite set of players inside a larger one -/

section Restrict

variable (sees : V → V → Prop) (W : Finset V)

/-- Extend a colouring of `W` by `false`. -/
noncomputable def pad (g : W → Bool) : V → Bool := fun v => if h : v ∈ W then g ⟨v, h⟩ else false

/-- **Extension passes to finite sets of players.** If every Markov kernel on true colourings
extends to a family of laws on reports, then every model on a finite set `W` of players, who see
only hats in `W`, extends. -/
theorem extendable_restrict
    (H : ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      ∃ P, Extends sees P κ) :
    R6.H6L.ExtendReader.Extendable fun j i : W => sees j i := by
  intro κ' hκ'
  let m : (W → Bool) → Measure (V → Bool) := fun x => ofLaw (κ' x) (pad W)
  let κ : Kernel (V → Bool) (V → Bool) :=
    ⟨fun x => m (W.restrict x), (Measurable.of_discrete (f := m)).comp (measurable_restr W)⟩
  have κx : ∀ x, κ x = m (W.restrict x) := fun _ => rfl
  have val : ∀ (F : Finset V) x g, κ x (cyl F g) =
      if ∀ j ∈ F, j ∉ W → g j = false then ENNReal.ofReal (R6.H6L.ExtendReader.marg
        (Finset.univ.filter fun w : W => w.1 ∈ F) (κ' (W.restrict x)) (W.restrict g)) else 0 := by
    intro F x g
    rw [κx, ofLaw_apply (hκ'.1 _).1 _ (measurableSet_cyl F g)]
    have e : ∀ h : W → Bool, pad W h ∈ cyl F g ↔ (∀ j ∈ F, j ∉ W → g j = false) ∧
        ∀ w ∈ Finset.univ.filter (fun w : W => w.1 ∈ F), h w = W.restrict g w := by
      intro h
      constructor
      · intro hh
        refine ⟨fun j hj hW => by simpa [pad, hW] using (hh j hj).symm, fun w hw => ?_⟩
        have := hh w.1 (Finset.mem_filter.1 hw).2
        simpa [pad] using this
      · rintro ⟨h1, h2⟩ j hj
        by_cases hW : j ∈ W
        · have := h2 ⟨j, hW⟩ (by simpa using hj)
          simpa [pad, hW] using this
        · simp [pad, hW, h1 j hj hW]
    split_ifs with h
    · simp only [e, and_iff_right h]
      rw [R6.H6L.ExtendReader.marg, Finset.sum_filter]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by congr
    · simp only [e, h, false_and, ite_false, Finset.sum_const_zero, ENNReal.ofReal_zero]
  have hκ : NoSig sees κ := by
    intro F x y hxy
    refine (map_restrict_eq_iff F _ _).2 fun g => ?_
    rw [val, val, hκ'.2 _ (W.restrict x) (W.restrict y) fun j hj i hi =>
      hxy j.1 (Finset.mem_filter.1 hj).2 i.1 hi]
  obtain ⟨P, hP1, hP2, hP3⟩ := H κ ⟨fun x => ofLaw_prob (hκ'.1 _) _⟩ hκ
  let r : (W → W → Bool) → V → V → Bool := fun y v i =>
    if h : v ∈ W ∧ i ∈ W then y ⟨v, h.1⟩ ⟨i, h.2⟩ else false
  have mr := measurable_restr W
  refine ⟨fun y g => (P (r y)).real (W.restrict ⁻¹' ({g} : Set (W → Bool))),
    ⟨fun y => isLaw_real _ mr, fun F y y' hy g => ?_⟩, fun x g => ?_⟩
  · rw [marg_real _ mr, marg_real _ mr]
    have e : {h : V → Bool | ∀ j ∈ F, W.restrict h j = g j}
        = cyl (F.map (Function.Embedding.subtype _)) (pad W g) := by
      ext h
      simp only [cyl, Set.mem_ofPred_eq, Finset.mem_map, Function.Embedding.subtype_apply]
      constructor
      · rintro H _ ⟨j, hj, rfl⟩
        simpa [pad] using H j hj
      · intro H j hj
        simpa [pad] using H j.1 ⟨j, hj, rfl⟩
    rw [e, measureReal_def, measureReal_def]
    congr 1
    refine (map_restrict_eq_iff _ _ _).1 (hP2 _ _ _ fun j hj i hi => ?_) _
    obtain ⟨j, hjF, rfl⟩ := Finset.mem_map.1 hj
    by_cases hi' : i ∈ W
    · simpa [r, hi'] using hy j hjF ⟨i, hi'⟩ hi
    · simp [r, hi']
  · have e : W.restrict ⁻¹' ({g} : Set (W → Bool)) = cyl W (pad W g) := by
      ext h
      simp only [cyl, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      constructor
      · intro H j hj
        simpa [pad, hj] using H ⟨j, hj⟩
      · intro H j
        simpa [pad] using H j.1 j.2
    have e2 : P (r fun _ => x) (cyl W (pad W g)) = P (fun _ => pad W x) (cyl W (pad W g)) := by
      refine (map_restrict_eq_iff _ _ _).1 (hP2 _ _ _ fun j hj i _ => ?_) _
      by_cases hi' : i ∈ W <;> simp [r, pad, hj, hi']
    have rp : ∀ z : W → Bool, W.restrict (pad W z) = z := fun z => by
      funext j; simp [pad, Finset.restrict]
    have mu : ∀ p : (W → Bool) → ℝ, R6.H6L.ExtendReader.marg
        (Finset.univ.filter fun w : W => w.1 ∈ W) p g = p g := by
      intro p
      rw [R6.H6L.ExtendReader.marg]
      convert Finset.sum_singleton p g
      ext h; simp [funext_iff]
    show (P (r fun _ => x)).real (W.restrict ⁻¹' ({g} : Set (W → Bool))) = κ' x g
    rw [e, measureReal_def, e2, hP3, val, ite_eq_left fun j hj hn => absurd hj hn, rp, rp, mu,
      ENNReal.toReal_ofReal ((hκ'.1 x).1 g)]

end Restrict

/-- **Either pattern rules out extension.** Some Markov kernel on true colourings is no-signalling
and no no-signalling family of laws on reports returns it, measurable or not. -/
theorem exists_kernel_without_box {sees : V → V → Prop} (h : ObsA sees ∨ ObsB sees) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧
      ∀ P, ¬ Extends sees P κ := by
  by_contra hc
  push Not at hc
  have key := fun W : Finset V => (R6.H6L.ExtendReader.extendable_iff_no_obstruction _).1
    (extendable_restrict sees W hc)
  rcases h with ⟨i, j, k, p, q, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨z, a, b, p, q, h1, h2, h3, h4, h5, h6⟩
  · refine (key {i, j, k, p, q}).1 ⟨⟨i, ?_⟩, ⟨j, ?_⟩, ⟨k, ?_⟩, ⟨p, ?_⟩, ⟨q, ?_⟩,
      fun e => h1 (congrArg Subtype.val e), h2, h3, h4, h5, h6, h7⟩ <;> simp
  · refine (key {z, a, b, p, q}).2 ⟨⟨z, ?_⟩, ⟨a, ?_⟩, ⟨b, ?_⟩, ⟨p, ?_⟩, ⟨q, ?_⟩,
      h1, h2, h3, h4, h5, h6⟩ <;> simp

/-! ## Disjoint views -/

/-- One colouring from the reports, when no hat is seen twice. -/
noncomputable def glue (sees : V → V → Prop) (y : V → V → Bool) (i : V) : Bool :=
  if e : ∃ j, sees j i then y e.choose i else false

lemma glue_eq {sees : V → V → Prop} (h : Apart sees) (y : V → V → Bool) {j i : V}
    (hj : sees j i) : glue sees y i = y j i := by
  have e : ∃ j, sees j i := ⟨j, hj⟩
  have : e.choose = j := by
    by_contra ne
    exact h _ _ ne i e.choose_spec hj
  simp only [glue, dite_eq_left e, this]

lemma measurable_glue (sees : V → V → Prop) : Measurable (glue sees) := by
  refine Measurable.of_eval fun i => ?_
  by_cases e : ∃ j, sees j i
  · simp only [glue, dite_eq_left e]
    exact (measurable_pi_apply i).comp (measurable_pi_apply e.choose)
  · simp only [glue, dite_eq_right e]
    exact measurable_const

/-- **Disjoint views: every family of laws extends**, by gluing the reports. Any set of players. -/
theorem extends_glue {sees : V → V → Prop} (h : Apart sees) (κ : (V → Bool) → Measure (V → Bool))
    (h1 : ∀ x, IsProbabilityMeasure (κ x)) (hκ : NoSig sees κ) :
    Extends sees (fun y => κ (glue sees y)) κ := by
  refine ⟨fun y => h1 _, fun F y y' hy => hκ F _ _ fun j hj i hi => ?_, fun x => ?_⟩
  · rw [glue_eq h y hi, glue_eq h y' hi, hy j hj i hi]
  · have := h1 x
    have := h1 (glue sees fun _ => x)
    exact ext_restrict fun F => hκ F _ _ fun j _ i hi => glue_eq h _ hi

/-- **Disjoint views: every Markov kernel extends to a Markov kernel.** Any set of players. -/
theorem kernel_extends_of_apart {sees : V → V → Prop} (h : Apart sees)
    (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] (hκ : NoSig sees κ) :
    ∃ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β ∧ Extends sees β κ := by
  refine ⟨κ.comap (glue sees) (measurable_glue sees), inferInstance, ?_⟩
  have := extends_glue h κ (fun x => inferInstance) hκ
  have e : (κ.comap (glue sees) (measurable_glue sees) : (V → V → Bool) → Measure (V → Bool))
      = fun y => κ (glue sees y) := funext fun y => Kernel.comap_apply _ _ _
  rwa [e]

/-! ## The two patterns and the shape of the relation -/

section Shape

variable (sees : V → V → Prop)

/-- The proof of the finite case (#mya3wjay-3x8x4v), which does not use finiteness. -/
theorem apart_or_cored (hA : ¬ ObsA sees) (hB : ¬ ObsB sees) : Apart sees ∨ Cored sees := by
  refine or_iff_not_imp_left.2 fun hap => ?_
  by_cases nest : ∀ k l : V, (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i)
  · exact ⟨fun _ => True, fun k => Or.inl fun _ _ => trivial, fun k l _ _ => nest k l,
      fun k l _ h => absurd (fun _ _ => trivial) h⟩
  push Not at nest
  obtain ⟨a, b, ⟨u, hau, hbu⟩, ⟨v, hbv, hav⟩⟩ := nest
  have hab : a ≠ b := fun e => hbu (e ▸ hau)
  -- the core
  have core : ∀ a b : V, ∀ u v, sees a u → ¬ sees b u → sees b v → ¬ sees a v →
      ∀ k, ¬ (∀ i, sees a i ∧ sees b i → sees k i) → (∀ i, sees k i → sees a i) →
        ∀ i, sees k i → sees b i := by
    intro a b u v hau hbu hbv hav k hk hka s hs
    by_contra hbs
    push Not at hk
    obtain ⟨p, ⟨hap', hbp⟩, hkp⟩ := hk
    exact hA ⟨a, k, b, s, v, fun e => hkp (e ▸ hap'), hka s hs, hs, hbs, hbv, hav,
      fun h => hav (hka v h)⟩
  have c1 : ∀ k, (∀ i, sees k i → sees a i ∧ sees b i) ∨ (∀ i, sees a i ∧ sees b i → sees k i) := by
    intro k
    by_cases hk : ∀ i, sees a i ∧ sees b i → sees k i
    · exact Or.inr hk
    refine Or.inl fun i hi => ?_
    have hk' := hk
    push Not at hk'
    obtain ⟨p, ⟨hap', hbp⟩, hkp⟩ := hk'
    have un : ∀ t, sees k t → sees a t ∨ sees b t := by
      intro t ht
      by_contra h
      push Not at h
      exact hA ⟨a, b, k, p, t, hab, hap', hbp, hkp, ht, h.1, h.2⟩
    have side : (∀ t, sees k t → sees a t) ∨ (∀ t, sees k t → sees b t) := by
      by_contra h
      push Not at h
      obtain ⟨⟨s, hks, has⟩, ⟨t, hkt, hbt⟩⟩ := h
      exact hB ⟨k, a, b, t, s, hkt, (un t hkt).resolve_right hbt, hbt, hks,
        (un s hks).resolve_left has, has⟩
    rcases side with h | h
    · exact ⟨h i hi, core a b u v hau hbu hbv hav k hk h i hi⟩
    · exact ⟨core b a v u hbv hav hau hbu k (fun H => hk fun i hi => H i ⟨hi.2, hi.1⟩) h i hi,
        h i hi⟩
  refine ⟨fun i => sees a i ∧ sees b i, c1, fun k l hk hl => ?_, fun k l hkl hk hl s hks hls => ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨⟨s, hks, hls⟩, ⟨t, hlt, hkt⟩⟩ := h
    exact hB ⟨a, k, l, s, t, (hk s hks).1, hks, hls, (hl t hlt).1, hlt, hkt⟩
  have Ck := (c1 k).resolve_left hk
  have Cl := (c1 l).resolve_left hl
  -- a petal pair with a common hat outside the core
  have petal : ∀ a b : V, ∀ u v, sees a u → ¬ sees b u → sees b v → ¬ sees a v →
      (∀ i, sees a i ∧ sees b i → sees k i) → (∀ i, sees a i ∧ sees b i → sees l i) →
      ¬ sees a s → False := by
    intro a b u v hau hbu hbv hav Ck Cl has
    have cov : ∀ t, sees a t → sees k t ∨ sees l t := by
      intro t ht
      by_contra h
      push Not at h
      exact hA ⟨k, l, a, s, t, hkl, hks, hls, has, ht, h.1, h.2⟩
    have side : (∀ t, sees a t → sees k t) ∨ (∀ t, sees a t → sees l t) := by
      by_contra h
      push Not at h
      obtain ⟨⟨p, hap', hkp⟩, ⟨q, haq, hlq⟩⟩ := h
      exact hB ⟨a, k, l, q, p, haq, (cov q haq).resolve_right hlq, hlq, hap',
        (cov p hap').resolve_left hkp, hkp⟩
    have finish : ∀ m, sees m s → (∀ t, sees a t → sees m t) → False := by
      intro m hms ham
      by_cases hbm : ∀ t, sees b t → sees m t
      · exact hB ⟨m, a, b, u, v, ham u hau, hau, hbu, hbm v hbv, hbv, hav⟩
      push Not at hbm
      obtain ⟨t, hbt, hmt⟩ := hbm
      exact hA ⟨a, m, b, u, t, fun e => has (e ▸ hms), hau, ham u hau, hbu, hbt,
        fun h => hmt (ham t h), hmt⟩
    rcases side with h | h
    · exact finish k hks h
    · exact finish l hls h
  by_contra hs
  rcases not_and_or.1 hs with h | h
  · exact petal a b u v hau hbu hbv hav Ck Cl h
  · exact petal b a v u hbv hav hau hbu (fun i hi => Ck i ⟨hi.2, hi.1⟩)
      (fun i hi => Cl i ⟨hi.2, hi.1⟩) h

/-- **For any set of players**, neither pattern occurs exactly when the views are disjoint or
cored. -/
theorem no_obstruction_iff : (¬ ObsA sees ∧ ¬ ObsB sees) ↔ Apart sees ∨ Cored sees := by
  refine ⟨fun h => apart_or_cored sees h.1 h.2, fun h => ?_⟩
  rcases h with h | ⟨C, h1, h2, h3⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨i, j, k, p, q, hij, hi, hj, -⟩
      exact h i j hij p hi hj
    · rintro ⟨z, a, b, p, q, hzp, hap, hbp, hzq, hbq, haq⟩
      exact h z a (fun e => haq (e ▸ hzq)) p hzp hap
  · have inn : ∀ k p q, sees k q → ¬ sees k p → C p → C q := fun k p q hq hp hC =>
      (h1 k).elim (fun h => h q hq) fun h => absurd (h p hC) hp
    have share : ∀ i j p, i ≠ j → sees i p → sees j p → ¬ C p → False := by
      intro i j p hij hi hj hC
      exact hC (h3 i j hij (fun h => hC (h p hi)) (fun h => hC (h p hj)) p hi hj)
    -- two players, each with a hat in `C` that the other misses
    have cross : ∀ a b p q, sees a p → ¬ sees b p → sees b q → ¬ sees a q → C p → C q → False := by
      intro a b p q hap hbp hbq haq hp hq
      have ha := (h1 a).resolve_right fun h => haq (h q hq)
      have hb := (h1 b).resolve_right fun h => hbp (h p hp)
      rcases h2 a b ha hb with h | h
      · exact hbp (h p hap)
      · exact haq (h q hbq)
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j, k, p, q, hij, hi, hj, hkp, hkq, hiq, -⟩
      have hp : C p := by_contra fun hC => share i j p hij hi hj hC
      exact cross i k p q hi hkp hkq hiq hp (inn k p q hkq hkp hp)
    · rintro ⟨z, a, b, p, q, hzp, hap, hbp, hzq, hbq, haq⟩
      have hp : C p := by_contra fun hC => share z a p (fun e => haq (e ▸ hzq)) hzp hap hC
      exact cross a b p q hap hbp hbq haq hp (inn b p q hbq hbp hp)

end Shape

/-! ## Instances -/

/-- Players `0, 1, 2, ...`; `0` and `1` see hat `2`, player `2` sees hat `0`, others see nothing. -/
def seesEx (j i : ℕ) : Prop := (j ≤ 1 ∧ i = 2) ∨ (j = 2 ∧ i = 0)

/-- The hypothesis of `exists_kernel_without_box` holds for a relation on infinitely many players. -/
theorem exists_kernel_without_box_nonvacuous : ∃ sees : ℕ → ℕ → Prop, ObsA sees ∨ ObsB sees :=
  ⟨seesEx, Or.inl ⟨0, 1, 2, 2, 0, by decide, by simp [seesEx], by simp [seesEx], by simp [seesEx],
    by simp [seesEx], by simp [seesEx], by simp [seesEx]⟩⟩

theorem exists_kernel_without_box_instance :
    ∃ κ : Kernel (ℕ → Bool) (ℕ → Bool), IsMarkovKernel κ ∧ NoSig seesEx κ ∧
      ∀ P, ¬ Extends seesEx P κ :=
  exists_kernel_without_box (Or.inl ⟨0, 1, 2, 2, 0, by decide, by simp [seesEx],
    by simp [seesEx], by simp [seesEx], by simp [seesEx], by simp [seesEx], by simp [seesEx]⟩)

end R8.H8D.Count

#print axioms R8.H8D.Count.extendable_restrict
#print axioms R8.H8D.Count.exists_kernel_without_box
#print axioms R8.H8D.Count.extends_glue
#print axioms R8.H8D.Count.kernel_extends_of_apart
#print axioms R8.H8D.Count.no_obstruction_iff
#print axioms R8.H8D.Count.exists_kernel_without_box_nonvacuous
#print axioms R8.H8D.Count.exists_kernel_without_box_instance
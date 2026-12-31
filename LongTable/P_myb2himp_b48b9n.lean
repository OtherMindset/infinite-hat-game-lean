import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.ProductMeasure

/-!
# No-signalling for finite sets of players is no-signalling for every set of players

Players are the elements of any type `J`; player `j` has an input in `I` and an output in `O`. A joint
input is `z : J → I`, a joint output is `a : J → O`, with the product sigma-algebra. The marginal of a
law `P` on a set `U` of players is its image under restriction to `U`.

* `marginal_eq_iff`: two probability laws have equal marginals on `U` exactly when they have equal
  marginals on every finite subset of `U`.
* `finite_iff_every_set`: for a family of probability laws, one for each joint input, three conditions
  are equivalent (stated as: first iff third, and second iff third): equal marginals on every finite set of players whose inputs agree; the same for
  every set, finite or not; equal marginals on the set of all players whose inputs agree.
* `kernel_finite_iff_agreement`: the same for a Markov kernel (first condition against third), with
  the conditions written out.
* `sight_finite_iff_every_set`: the same when player `j` sees only the hats `i` with `sees j i`, for
  kernels on hat assignments.

Only Mathlib is imported.
-/

open MeasureTheory ProbabilityTheory

namespace R11.H11D.FiniteSets

variable {J I O : Type*} [MeasurableSpace O]

lemma measurable_restrict (U : Set J) : Measurable (U.domRestrict : (J → O) → U → O) :=
  Measurable.of_eval fun j => measurable_pi_apply j.1

/-- **A law is determined by its marginals on finite sets.** Two probability laws on joint outputs have
the same marginal on a set `U` of players if and only if they have the same marginal on every finite
subset of `U`. -/
theorem marginal_eq_iff (P Q : Measure (J → O)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (U : Set J) :
    P.map U.domRestrict = Q.map U.domRestrict ↔
      ∀ F : Finset J, (∀ j ∈ F, j ∈ U) →
        P.map (F : Set J).domRestrict = Q.map (F : Set J).domRestrict := by
  have mU := measurable_restrict (O := O) U
  constructor
  · intro h F hF
    let r : (U → O) → ↥(F : Set J) → O := fun a j => a ⟨j.1, hF j.1 j.2⟩
    have mr : Measurable r := Measurable.of_eval fun j => measurable_pi_apply _
    have := congrArg (Measure.map r) h
    rwa [Measure.map_map mr mU, Measure.map_map mr mU] at this
  · intro h
    have pP : IsProbabilityMeasure (P.map U.domRestrict) :=
      (Measure.isProbabilityMeasure_map_iff mU.aemeasurable).2 inferInstance
    have pQ : IsProbabilityMeasure (Q.map U.domRestrict) :=
      (Measure.isProbabilityMeasure_map_iff mU.aemeasurable).2 inferInstance
    have mG (G : Finset U) : Measurable (G.restrict : (U → O) → G → O) :=
      Measurable.of_eval fun j => measurable_pi_apply j.1
    have : ∀ G : Finset U, IsProbabilityMeasure ((Q.map U.domRestrict).map G.restrict) := fun G =>
      (Measure.isProbabilityMeasure_map_iff (mG G).aemeasurable).2 inferInstance
    refine IsProjectiveLimit.unique
      (P := fun G : Finset U => (Q.map U.domRestrict).map G.restrict) (fun G => ?_) fun G => rfl
    let F : Finset J := G.map (Function.Embedding.subtype _)
    have hF : ∀ j ∈ F, j ∈ U := fun j hj => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hj; exact k.2
    let r : (↥(F : Set J) → O) → G → O := fun a j =>
      a ⟨j.1.1, Finset.mem_map.2 ⟨j.1, j.2, rfl⟩⟩
    have mr : Measurable r := Measurable.of_eval fun j => measurable_pi_apply _
    have := congrArg (Measure.map r) (h F hF)
    rw [Measure.map_map mr (measurable_restrict _), Measure.map_map mr (measurable_restrict _)] at this
    beta_reduce
    rw [Measure.map_map (mG G) mU, Measure.map_map (mG G) mU]
    exact this

/-- **Finite sets, all sets, the agreement set.** `e z` is a probability law on joint outputs for each
joint input `z`; nothing is asked about how it depends on `z`. -/
theorem finite_iff_every_set (e : (J → I) → Measure (J → O)) (he : ∀ z, IsProbabilityMeasure (e z)) :
    ((∀ (F : Finset J) (z w : J → I), (∀ j ∈ F, z j = w j) →
        (e z).map (F : Set J).domRestrict = (e w).map (F : Set J).domRestrict) ↔
      ∀ z w : J → I,
        (e z).map (Set.domRestrict {j | z j = w j}) = (e w).map (Set.domRestrict {j | z j = w j})) ∧
    ((∀ (U : Set J) (z w : J → I), (∀ j ∈ U, z j = w j) →
        (e z).map U.domRestrict = (e w).map U.domRestrict) ↔
      ∀ z w : J → I,
        (e z).map (Set.domRestrict {j | z j = w j}) = (e w).map (Set.domRestrict {j | z j = w j})) := by
  have h12 : (∀ (F : Finset J) (z w : J → I), (∀ j ∈ F, z j = w j) →
      (e z).map (F : Set J).domRestrict = (e w).map (F : Set J).domRestrict) →
      ∀ (U : Set J) (z w : J → I), (∀ j ∈ U, z j = w j) →
        (e z).map U.domRestrict = (e w).map U.domRestrict := fun h U z w hU =>
    (marginal_eq_iff (e z) (e w) U).2 fun F hF => h F z w fun j hj => hU j (hF j hj)
  have h31 : (∀ z w : J → I,
      (e z).map (Set.domRestrict {j | z j = w j}) = (e w).map (Set.domRestrict {j | z j = w j})) →
      ∀ (F : Finset J) (z w : J → I), (∀ j ∈ F, z j = w j) →
        (e z).map (F : Set J).domRestrict = (e w).map (F : Set J).domRestrict := fun h F z w hF =>
    (marginal_eq_iff (e z) (e w) _).1 (h z w) F hF
  exact ⟨⟨fun h z w => h12 h _ z w fun _ hj => hj, h31⟩,
    ⟨fun h z w => h _ z w fun _ hj => hj, fun h => h12 (h31 h)⟩⟩

/-- **For a Markov kernel**: equal marginals on every finite set of players whose inputs agree give
equal marginals on the set of all players whose inputs agree, and conversely. -/
theorem kernel_finite_iff_agreement [MeasurableSpace I] (κ : Kernel (J → I) (J → O))
    [IsMarkovKernel κ] :
    (∀ (F : Finset J) (z w : J → I), (∀ j ∈ F, z j = w j) →
      (κ z).map (F : Set J).domRestrict = (κ w).map (F : Set J).domRestrict) ↔
    ∀ z w : J → I,
      (κ z).map (Set.domRestrict {j | z j = w j}) = (κ w).map (Set.domRestrict {j | z j = w j}) :=
  (finite_iff_every_set κ fun _ => inferInstance).1

/-- **For a sight relation**: `sees j i` says that player `j` sees hat `i`, and `κ x` is the law of the
joint output at the hat assignment `x`. If the marginal on every finite set of players depends only on
the hats its members see, so does the marginal on every set of players, and conversely. -/
theorem sight_finite_iff_every_set (sees : J → J → Prop) [MeasurableSpace I]
    (κ : Kernel (J → I) (J → O)) [IsMarkovKernel κ] :
    (∀ (F : Finset J) (x y : J → I), (∀ j ∈ F, ∀ i, sees j i → x i = y i) →
      (κ x).map (F : Set J).domRestrict = (κ y).map (F : Set J).domRestrict) ↔
    ∀ (U : Set J) (x y : J → I), (∀ j ∈ U, ∀ i, sees j i → x i = y i) →
      (κ x).map U.domRestrict = (κ y).map U.domRestrict :=
  ⟨fun h U x y hU => (marginal_eq_iff (κ x) (κ y) U).2 fun F hF => h F x y fun j hj => hU j (hF j hj),
    fun h F x y hF => h F x y hF⟩

/-! ## Witnesses

Countably many players with bits as inputs and outputs, as in the infinite hat game. -/

universe u v w

theorem marginal_eq_iff_nonvacuous : ∃ (J : Type u) (O : Type v) (_ : MeasurableSpace O)
    (P Q : Measure (J → O)) (_ : Set J), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q :=
  ⟨PUnit, PUnit, ⊤, Measure.dirac fun _ => ⟨⟩, Measure.dirac fun _ => ⟨⟩, ∅, inferInstance,
    inferInstance⟩

theorem finite_iff_every_set_nonvacuous : ∃ (J : Type u) (I : Type v) (O : Type w)
    (_ : MeasurableSpace O) (e : (J → I) → Measure (J → O)), ∀ z, IsProbabilityMeasure (e z) :=
  ⟨PUnit, PUnit, PUnit, ⊤, fun _ => Measure.dirac fun _ => ⟨⟩, fun _ => inferInstance⟩

theorem kernel_finite_iff_agreement_nonvacuous : ∃ (J : Type u) (I : Type v) (O : Type w)
    (_ : MeasurableSpace O) (_ : MeasurableSpace I) (κ : Kernel (J → I) (J → O)), IsMarkovKernel κ :=
  ⟨PUnit, PUnit, PUnit, ⊤, ⊤, Kernel.const _ (Measure.dirac fun _ => ⟨⟩), inferInstance⟩

theorem sight_finite_iff_every_set_nonvacuous : ∃ (J : Type u) (I : Type v) (O : Type w)
    (_ : MeasurableSpace O) (_ : J → J → Prop) (_ : MeasurableSpace I) (κ : Kernel (J → I) (J → O)),
    IsMarkovKernel κ :=
  ⟨PUnit, PUnit, PUnit, ⊤, fun _ _ => False, ⊤, Kernel.const _ (Measure.dirac fun _ => ⟨⟩),
    inferInstance⟩

/-- Every player answers the first bit of its own input. -/
noncomputable def answerFirst : Kernel (ℕ → ℕ → Bool) (ℕ → Bool) :=
  Kernel.deterministic (fun z j => z j 0) (by fun_prop)

instance : IsMarkovKernel answerFirst := by unfold answerFirst; infer_instance

lemma answerFirst_map (z w : ℕ → ℕ → Bool) (U : Set ℕ) (h : ∀ j ∈ U, z j = w j) :
    (answerFirst z).map U.domRestrict = (answerFirst w).map U.domRestrict := by
  rw [answerFirst, Kernel.deterministic_apply, Kernel.deterministic_apply,
    Measure.map_dirac' (measurable_restrict U), Measure.map_dirac' (measurable_restrict U)]
  congr 1
  funext j
  exact congrFun (h j.1 j.2) 0

/-- Every player answers the first bit of its input. At the joint input where every bit is `0`, and at
the one where players `0, 1, 2` read only `1`s and the others only `0`s, the marginals on the infinite
set `{j | 3 ≤ j}` of players with equal inputs agree; obtained from the finite sets. -/
theorem kernel_finite_iff_agreement_instance :
    (answerFirst fun _ _ => false).map
        (Set.domRestrict {j : ℕ | (fun _ : ℕ => false) = fun _ : ℕ => decide (j < 3)}) =
      (answerFirst fun j _ => decide (j < 3)).map
        (Set.domRestrict {j : ℕ | (fun _ : ℕ => false) = fun _ : ℕ => decide (j < 3)}) :=
  (kernel_finite_iff_agreement answerFirst).1 (fun F z w h => answerFirst_map z w F h)
    (fun _ _ => false) fun j _ => decide (j < 3)

/-- The everybody-answers-`0` law and the everybody-answers-`1` law have different marginals on the
even players, since they differ on the finite set `{0}`. -/
theorem marginal_eq_iff_instance :
    ¬ (Measure.dirac (fun _ : ℕ => false)).map (Set.domRestrict {j : ℕ | Even j}) =
      (Measure.dirac (fun _ : ℕ => true)).map (Set.domRestrict {j : ℕ | Even j}) := by
  intro h
  have := (marginal_eq_iff _ _ _).1 h {0} (by simp)
  rw [Measure.map_dirac' (measurable_restrict _), Measure.map_dirac' (measurable_restrict _)] at this
  have := congrFun (dirac_eq_dirac_iff.1 this) ⟨0, by simp⟩
  simp at this

/-- The kernel in which everybody repeats player `0`'s first bit fails the first and the third condition
of `finite_iff_every_set` alike; the third is refuted here through the finite set `{1}`. -/
theorem finite_iff_every_set_instance :
    ¬ ∀ z w : ℕ → ℕ → Bool,
      (Measure.dirac fun _ : ℕ => z 0 0).map (Set.domRestrict {j | z j = w j}) =
        (Measure.dirac fun _ : ℕ => w 0 0).map (Set.domRestrict {j | z j = w j}) := by
  intro h
  have := ((finite_iff_every_set (fun z : ℕ → ℕ → Bool => Measure.dirac fun _ : ℕ => z 0 0)
    fun _ => inferInstance).1).2 h {1} (fun _ _ => false) (fun j _ => decide (j = 0)) (by simp)
  rw [Measure.map_dirac' (measurable_restrict _), Measure.map_dirac' (measurable_restrict _)] at this
  have := congrFun (dirac_eq_dirac_iff.1 this) ⟨1, by simp⟩
  simp at this

/-- Every player answers the colour of the next hat, on hat assignments. -/
noncomputable def answerNext : Kernel (ℕ → Bool) (ℕ → Bool) :=
  Kernel.deterministic (fun x j => x (j + 1)) (by fun_prop)

instance : IsMarkovKernel answerNext := by unfold answerNext; infer_instance

/-- In the line game, where player `j` sees the hats `i > j`, let everybody answer the colour of the next
hat. The hat assignment "all `0`" and the one with `1`s exactly at the hats `0, ..., 5` give the same
joint law of the answers of all players `j ≥ 5`, an infinite set; obtained from the finite sets. -/
theorem sight_finite_iff_every_set_instance :
    (answerNext fun _ => false).map (Set.domRestrict {j : ℕ | 5 ≤ j}) =
      (answerNext fun i => decide (i ≤ 5)).map (Set.domRestrict {j : ℕ | 5 ≤ j}) :=
  (sight_finite_iff_every_set (fun j i : ℕ => j < i) answerNext).1 (fun F x y h => by
    rw [answerNext, Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.map_dirac' (measurable_restrict _), Measure.map_dirac' (measurable_restrict _)]
    congr 1
    funext j
    exact h j.1 j.2 _ (Nat.lt_succ_self _)) _ _ _ fun j (hj : 5 ≤ j) i hi =>
      (decide_eq_false (by omega : ¬ i ≤ 5)).symm

end R11.H11D.FiniteSets

#print axioms R11.H11D.FiniteSets.marginal_eq_iff
#print axioms R11.H11D.FiniteSets.finite_iff_every_set
#print axioms R11.H11D.FiniteSets.kernel_finite_iff_agreement
#print axioms R11.H11D.FiniteSets.sight_finite_iff_every_set
#print axioms R11.H11D.FiniteSets.marginal_eq_iff_nonvacuous
#print axioms R11.H11D.FiniteSets.finite_iff_every_set_nonvacuous
#print axioms R11.H11D.FiniteSets.kernel_finite_iff_agreement_nonvacuous
#print axioms R11.H11D.FiniteSets.sight_finite_iff_every_set_nonvacuous
#print axioms R11.H11D.FiniteSets.marginal_eq_iff_instance
#print axioms R11.H11D.FiniteSets.finite_iff_every_set_instance
#print axioms R11.H11D.FiniteSets.kernel_finite_iff_agreement_instance
#print axioms R11.H11D.FiniteSets.sight_finite_iff_every_set_instance
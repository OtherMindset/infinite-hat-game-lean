import LongTable.P_my9k0wuf_6m5cz4
import LongTable.P_myany8zn_wxdjxa
import LongTable.P_mya4bbqe_iboo3v

/-! Two closed facts about particular sight relations; `sees j i` says that player `j` sees hat `i`.

1. `sees4_obsA`: the four-player relation `R5.H5.Box.sees4` (post my9k0wuf-6m5cz4) has the pattern
`R8.H8D.Count.ObsA` (post myany8zn-wxdjxa). `sees4_obsA_reader` writes both out.

2. `arc_deletion`: three players, numbered 0, 1, 2 for players 1, 2, 3. In `s`, players 0 and 1 see
each other and player 0 sees player 2; in `t` the last arc is deleted. No path of arcs leads from 2
back to 0, so the arc lies on no directed cycle. Every win law of `t` is one of `s`, and some win law
of `s` is not one of `t`. A win law is `R6.H6L.LinSym.IsWinLaw` (post mya4bbqe-iboo3v), written out
in the first clause. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace R11.H11B.Graphs

theorem sees4_obsA : R8.H8D.Count.ObsA R5.H5.Box.sees4 :=
  ⟨1, 2, 0, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `sees4` and `ObsA` written out, with players 1 and 2 sharing hat 0, unseen by player 0, who sees
hat 1, unseen by players 1 and 2. -/
theorem sees4_obsA_reader :
    let sees : Fin 4 → Fin 4 → Prop := fun j i =>
      (j = 0 ∧ (i = 1 ∨ i = 2)) ∨ ((j = 1 ∨ j = 2) ∧ (i = 0 ∨ i = 3))
    sees = R5.H5.Box.sees4 ∧ (1 : Fin 4) ≠ 2 ∧ sees 1 0 ∧ sees 2 0 ∧ ¬ sees 0 0 ∧ sees 0 1 ∧
      ¬ sees 1 1 ∧ ¬ sees 2 1 := by
  refine ⟨rfl, ?_⟩
  decide

/-- Players 0 and 1 see each other; player 0 sees hat 2. -/
def s (j i : Fin 3) : Prop := (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) ∨ (j = 0 ∧ i = 2)

/-- `s` without the arc by which player 0 sees hat 2. -/
def t (j i : Fin 3) : Prop := (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0)

instance : DecidableRel s := fun j i => by unfold s; infer_instance
instance : DecidableRel t := fun j i => by unfold t; infer_instance

lemma t_le_s (j i : Fin 3) (h : t j i) : s j i := h.elim Or.inl fun h => Or.inr (Or.inl h)

lemma no_return : ¬ Relation.ReflTransGen s 2 0 := by
  have key : ∀ b, Relation.ReflTransGen s 2 b → b = 2 := by
    intro b h
    induction h with
    | refl => rfl
    | tail _ hbc ih =>
      subst ih
      exact absurd hbc (by revert hbc; rename_i c _; revert c; decide)
  intro h
  exact absurd (key 0 h) (by decide)

lemma mono (μ : Measure (Fin 3 → Bool)) (h : R6.H6L.LinSym.IsWinLaw t μ) :
    R6.H6L.LinSym.IsWinLaw s μ := by
  obtain ⟨κ, hκ, hns, hμ⟩ := h
  exact ⟨κ, hκ, fun F x y hxy => hns F x y fun j hj i hi => hxy j hj i (t_le_s j i hi), hμ⟩

lemma differ : ∃ μ : Measure (Fin 3 → Bool), IsProbabilityMeasure μ ∧
    R6.H6L.LinSym.IsWinLaw s μ ∧ ¬ R6.H6L.LinSym.IsWinLaw t μ := by
  by_contra hc
  have h : ∀ μ : Measure (Fin 3 → Bool), IsProbabilityMeasure μ →
      (R6.H6L.LinSym.IsWinLaw s μ ↔ R6.H6L.LinSym.IsWinLaw t μ) := fun μ hμ =>
    ⟨fun hs => by_contra fun ht => hc ⟨μ, hμ, hs, ht⟩, mono μ⟩
  have h2 := (R6.H6L.LinSym.same_winLaws_iff s t).1 h Finset.univ
  have a : R6.H6L.LinSym.SelfSeen s Finset.univ := by unfold R6.H6L.LinSym.SelfSeen; decide
  have b : ¬ R6.H6L.LinSym.SelfSeen t Finset.univ := by unfold R6.H6L.LinSym.SelfSeen; decide
  exact b (h2.1 a)

/-- Deleting an arc on no directed cycle can change the set of win laws. -/
theorem arc_deletion :
    let fair : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let win : (Fin 3 → Fin 3 → Prop) → Measure (Fin 3 → Bool) → Prop := fun sees μ =>
      ∃ κ : Kernel (Fin 3 → Bool) (Fin 3 → Bool), IsMarkovKernel κ ∧
        (∀ (F : Finset (Fin 3)) (x y : Fin 3 → Bool), (∀ j ∈ F, ∀ i, sees j i → x i = y i) →
          ∀ c : Fin 3 → Bool,
            κ x {g | ∀ k ∈ F, g k = c k} = κ y {g | ∀ k ∈ F, g k = c k}) ∧
        ((Measure.infinitePi fun _ : Fin 3 => fair) ⊗ₘ κ).map
          (fun p j => decide (p.2 j = p.1 j)) = μ
    let s : Fin 3 → Fin 3 → Prop := fun j i =>
      (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) ∨ (j = 0 ∧ i = 2)
    let t : Fin 3 → Fin 3 → Prop := fun j i => (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0)
    (∀ j i, s j i ↔ t j i ∨ (j = 0 ∧ i = 2)) ∧ ¬ t 0 2 ∧ ¬ Relation.ReflTransGen s 2 0 ∧
      (∀ μ, IsProbabilityMeasure μ → win t μ → win s μ) ∧
      ∃ μ, IsProbabilityMeasure μ ∧ win s μ ∧ ¬ win t μ := by
  refine ⟨fun j i => ?_, ?_, no_return, fun μ _ h => mono μ h, differ⟩
  · show _ ↔ ((j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0)) ∨ (j = 0 ∧ i = 2)
    exact (or_assoc).symm
  · decide

/-- Because `sees4` has `ObsA`, some model for it on true colourings extends to no full box. -/
theorem sees4_obsA_instance : ∃ κ : Kernel (Fin 4 → Bool) (Fin 4 → Bool), IsMarkovKernel κ ∧
    R8.H8D.Count.NoSig R5.H5.Box.sees4 κ ∧
    ∀ P : (Fin 4 → Fin 4 → Bool) → Measure (Fin 4 → Bool),
      ¬ R8.H8D.Count.Extends R5.H5.Box.sees4 P κ :=
  R8.H8D.Count.exists_kernel_without_box (Or.inl sees4_obsA)

/-- The separating win law of `arc_deletion`, in the notation of post mya4bbqe-iboo3v. -/
theorem arc_deletion_instance : ∃ μ : Measure (Fin 3 → Bool), IsProbabilityMeasure μ ∧
    R6.H6L.LinSym.IsWinLaw s μ ∧ ¬ R6.H6L.LinSym.IsWinLaw t μ :=
  arc_deletion.2.2.2.2

end R11.H11B.Graphs

#print axioms R11.H11B.Graphs.sees4_obsA
#print axioms R11.H11B.Graphs.sees4_obsA_reader
#print axioms R11.H11B.Graphs.arc_deletion
#print axioms R11.H11B.Graphs.sees4_obsA_instance
#print axioms R11.H11B.Graphs.arc_deletion_instance
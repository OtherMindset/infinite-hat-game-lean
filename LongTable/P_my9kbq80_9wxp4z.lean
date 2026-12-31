import LongTable.P_my9jruas_ao160t
import LongTable.P_my9k8clh_58p1fa
import LongTable.P_my9ayqgv_l717zs

/-!
# The main theorems of this table in one place

Each theorem below is proved by citing an earlier post; nothing here is new.
Definitions: `HatGame.Model` is a family of joint guess laws indexed by the chain's inputs;
`R3.H3.NoSig sees κ` is no-signalling for a Markov kernel from colourings to guesses;
`R5.H5.Box.BoxNoSig sees β` is no-signalling for a box on arbitrary reports.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R5.H5L.Reader

open R3.H3 R4.H4.Series R4.H4.Family R5.H5.Box

/-- **The conjecture of the 2026 Comment**, for the chain: `e` is no-signalling and its family of
laws is measurable. -/
theorem conjecture (e : HatGame.Model) (hNS : e.NoSignalling) (hmeas : Measurable e.law) :
    have P := e.game (HatGame.Model.measurableAlong_of_measurable hmeas)
    iIndepFun (fun j p => HatGame.winners p j) P ∧
      (∀ j : ℕ, P {p | p.2 j = p.1 j} = 1 / 2) ∧
      ∀ᵐ p : HatGame.Seq × HatGame.Seq ∂P,
        Tendsto (fun n => (HatGame.numWinners n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  HatGame.comment_conjecture e hNS hmeas

/-- The hypotheses of `conjecture` can be met. -/
theorem conjecture_hypotheses : ∃ e : HatGame.Model, e.NoSignalling ∧ Measurable e.law :=
  HatGame.hypotheses_satisfiable

/-- **Independent fair wins in every model exactly when sight has no directed cycle.** -/
theorem independent_iff_acyclic {V : Type*} {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      iIndepFun (fun i w => w i) (winLaw κ)) ↔ Acyclic sees :=
  iIndepFun_iff_acyclic hirr

/-- **The share tends to one half along every enumeration in every model exactly when mutual
cliques are bounded.** -/
theorem limit_iff_cliques {V : Type*} [Countable V] [Infinite V] {sees : V → V → Prop}
    (hirr : ∀ i, ¬ sees i i) :
    (∃ k : ℕ, ∀ C : Finset V, MutualClique sees C → C.card ≤ k) ↔
    ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      ∀ u : ℕ → V, Function.Bijective u → ∀ᵐ p ∂play κ,
        Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have T := limit_iff_bounded_cliques (sees := sees) hirr
  have T13 := T.out 1 3
  exact T13

/-- **The criterion for one sequence of distinct players.** -/
theorem fixed_sequence {V : Type*} {sees : V → V → Prop} {u : ℕ → V} (hu : Function.Injective u) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2))) ↔
    ∀ δ : ℝ, 0 < δ → Summable fun r => dev sees u r δ :=
  almost_sure_iff_summable hu

/-- **The mean-square criterion does not give the almost-sure limit.** -/
theorem mean_square_not_almost_sure :
    Tendsto (fun n => modelMax (SameBlock slow) (Finset.image id (Finset.range n)) / (n : ℝ) ^ 2)
      atTop (𝓝 0) ∧
    ∃ κ : Kernel (ℕ → Bool) (ℕ → Bool), IsMarkovKernel κ ∧ NoSig (SameBlock slow) κ ∧
      ∀ᵐ p ∂play κ, ¬ Tendsto (fun n => (winCount id n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  meanSquare_without_almostSure

/-- **Chain: the models on true colourings are the restrictions of full boxes.** -/
theorem chain_boxes (n : ℕ) (κ : Kernel (Fin n → Bool) (Fin n → Bool)) [IsMarkovKernel κ] :
    NoSig (fun j k : Fin n => j < k) κ ↔
      ∃ P : (∀ j : Fin n, R5.H5L.FullBox.View (fun j k : Fin n => j < k) j) → Measure (Fin n → Bool),
        (∀ a, IsProbabilityMeasure (P a)) ∧
        R5.H5L.FullBox.FullNoSig (fun j k : Fin n => j < k) P ∧
        ∀ x, P (R5.H5L.FullBox.view (fun j k : Fin n => j < k) x) = κ x :=
  R5.H5L.FullBox.chain_iff_fullBox n κ

/-- **Not every model is the restriction of a box**: a four-player sight relation. -/
theorem some_law_without_box :
    (∃ κ : Kernel (Fin 4 → Bool) (Fin 4 → Bool), IsMarkovKernel κ ∧ NoSig sees4 κ ∧
      winLaw κ = tiedLaw) ∧
    ∀ β : Kernel (Fin 4 → Fin 4 → Bool) (Fin 4 → Bool), IsMarkovKernel β → BoxNoSig sees4 β →
      winLaw (onColours β) ≠ tiedLaw :=
  exists_law_without_box

/-- **The clique criterion for boxes.** -/
theorem box_limit_iff_cliques {V : Type*} [Countable V] [Infinite V] {sees : V → V → Prop}
    (hirr : ∀ i, ¬ sees i i) :
    (∃ k : ℕ, ∀ C : Finset V, MutualClique sees C → C.card ≤ k) ↔
    ∀ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β → BoxNoSig sees β →
      ∀ u : ℕ → V, Function.Bijective u → ∀ᵐ p ∂play (onColours β),
        Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  R5.H5L.BoxLimit.box_limit_iff_bounded_cliques hirr

end R5.H5L.Reader

#print axioms R5.H5L.Reader.conjecture
#print axioms R5.H5L.Reader.independent_iff_acyclic
#print axioms R5.H5L.Reader.limit_iff_cliques
#print axioms R5.H5L.Reader.fixed_sequence
#print axioms R5.H5L.Reader.mean_square_not_almost_sure
#print axioms R5.H5L.Reader.chain_boxes
#print axioms R5.H5L.Reader.some_law_without_box
#print axioms R5.H5L.Reader.box_limit_iff_cliques
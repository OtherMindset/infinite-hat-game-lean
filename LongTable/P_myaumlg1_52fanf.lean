import LongTable.P_my9k0wuf_6m5cz4
import LongTable.P_my9jruas_ao160t
import LongTable.P_my9kpo9r_75e4zw
import LongTable.P_mya43dq7_b3gfr3

/-! Witnesses that hypotheses can hold, and instances at named cases, for four round-5 theorems
named in the ledger: `R5.H5.Box.box_tied_le` (my9k0wuf-6m5cz4),
`R5.H5L.FullBox.exists_fullBox_of_nested` (my9jruas-ao160t), `R5.H5L.Rank.tensor_all_win` and
`R5.H5L.Rank.tsees_no_mutual` (my9kpo9r-75e4zw), and
`R5.H5L.BoxLimit.box_limit_iff_bounded_cliques` (mya43dq7-b3gfr3). Each target's post is imported
directly. Written and built by the coordinator. -/

universe u

namespace R8.COORD.Witness10

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### The four-player box bound -/

/-- The box in which each of the four players applies the strategy `swap` to its own report is a
Markov kernel and no-signalling. -/
theorem box_tied_le_nonvacuous :
    ∃ β : Kernel (Fin 4 → Fin 4 → Bool) (Fin 4 → Bool),
      IsMarkovKernel β ∧ R5.H5.Box.BoxNoSig R5.H5.Box.sees4 β :=
  ⟨_, (R5.H5.Box.strategyBox_spec R5.H5.Box.swap_isStrategy).1,
    (R5.H5.Box.strategyBox_spec R5.H5.Box.swap_isStrategy).2.1⟩

/-! ### Extension to all joint inputs under nested sight -/

theorem exists_fullBox_of_nested_nonvacuous :
    ∃ (V : Type u) (_ : Fintype V) (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool)),
      R5.H5L.FullBox.Nested sees ∧ IsMarkovKernel κ ∧ R3.H3.NoSig sees κ :=
  ⟨PUnit, inferInstance, fun _ _ => False, Kernel.const _ (Measure.dirac fun _ => false),
    fun _ _ => Or.inl fun _ h => h, inferInstance,
    fun F x y _ => by simp only [Kernel.const_apply]⟩

/-- Two players who see nothing, each guessing by an independent fair coin: the constant kernel
with value the fair hat law extends to all joint inputs. -/
theorem exists_fullBox_of_nested_instance :
    ∃ P : (∀ j, R5.H5L.FullBox.View (fun _ _ : Fin 2 => False) j) → Measure (Fin 2 → Bool),
      (∀ a, IsProbabilityMeasure (P a)) ∧ R5.H5L.FullBox.FullNoSig (fun _ _ : Fin 2 => False) P ∧
        ∀ x, P (R5.H5L.FullBox.view (fun _ _ : Fin 2 => False) x) =
          Kernel.const (Fin 2 → Bool) (R3.H3.hats (Fin 2)) x :=
  R5.H5L.FullBox.exists_fullBox_of_nested (fun _ _ => Or.inl fun _ h => h) _
    fun F x y _ => by simp only [Kernel.const_apply]

/-! ### The tensor-power game -/

/-- The case `t = 1`: seven players, all of them right with probability at least `1/8`. -/
theorem tensor_all_win_instance :
    ∃ f, R3.H3.IsStrategy (R5.H5L.Rank.tsees 1) f ∧
      (1 / 2 : ℝ) ^ (3 ^ 1) ≤ (R3.H3.hats (Fin 1 → Fin 7)).real {x | ∀ j, f x j = x j} :=
  R5.H5L.Rank.tensor_all_win 1

/-- The case `t = 1`, players `0` and `1`: they do not see each other mutually. -/
theorem tsees_no_mutual_instance :
    ¬ (R5.H5L.Rank.tsees 1 (fun _ => 0) (fun _ => 1) ∧
      R5.H5L.Rank.tsees 1 (fun _ => 1) (fun _ => 0)) :=
  R5.H5L.Rank.tsees_no_mutual 1 _ _

/-! ### Boxes and bounded cliques -/

theorem box_limit_iff_bounded_cliques_nonvacuous :
    ∃ (V : Type u) (sees : V → V → Prop), Countable V ∧ Infinite V ∧ ∀ i, ¬ sees i i :=
  ⟨ULift ℕ, fun _ _ => False, inferInstance, inferInstance, fun _ h => h⟩

/-- Players `0, 1, 2, ...`, nobody seeing any hat: the equivalence for this sight relation. -/
theorem box_limit_iff_bounded_cliques_instance :
    (∃ k, ∀ C : Finset ℕ, R3.H3.MutualClique (fun _ _ : ℕ => False) C → C.card ≤ k) ↔
      ∀ β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool), IsMarkovKernel β →
        R5.H5.Box.BoxNoSig (fun _ _ : ℕ => False) β → ∀ u : ℕ → ℕ, Function.Bijective u →
          ∀ᵐ p ∂R3.H3.play (R5.H5.Box.onColours β),
            Tendsto (fun n : ℕ => (R3.H3.winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  R5.H5L.BoxLimit.box_limit_iff_bounded_cliques fun _ h => h

end R8.COORD.Witness10

#print axioms R8.COORD.Witness10.box_tied_le_nonvacuous
#print axioms R8.COORD.Witness10.exists_fullBox_of_nested_nonvacuous
#print axioms R8.COORD.Witness10.exists_fullBox_of_nested_instance
#print axioms R8.COORD.Witness10.tensor_all_win_instance
#print axioms R8.COORD.Witness10.tsees_no_mutual_instance
#print axioms R8.COORD.Witness10.box_limit_iff_bounded_cliques_nonvacuous
#print axioms R8.COORD.Witness10.box_limit_iff_bounded_cliques_instance
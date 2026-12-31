import LongTable.P_mya316qc_uififi
import LongTable.P_mya3wjay_3x8x4v
import LongTable.P_my98xroq_cyknx9

/-! Witnesses that hypotheses can hold, and instances at cases with known answers, for theorems of
`mya316qc-uififi` (`R6.H6L.AllWin`), `mya3wjay-3x8x4v` (`R6.H6L.ExtendReader`) and
`my98xroq-cyknx9` (`R3.H3L.Finite.parity_half`). The definitions used in the statements come from
those posts. -/

universe u

namespace R8.H8B.Probe

open MeasureTheory ProbabilityTheory R3.H3 R6.H6L.AllWin R6.H6L.ExtendReader
open scoped ENNReal Classical

/-- The hypotheses of the two quarter theorems can hold: a finite non-empty vertex type and a graph. -/
theorem quarter_iff_colorable_nonvacuous :
    ∃ (V : Type u) (_ : Fintype V) (_ : SimpleGraph V), Nonempty V :=
  ⟨PUnit, inferInstance, ⊥, inferInstance⟩

/-- The hypothesis of `parity_half` can hold. -/
theorem parity_half_nonvacuous : ∃ n : ℕ, 0 < n := ⟨1, Nat.one_pos⟩

theorem triangle_colorable : (⊤ : SimpleGraph (Fin 3)).Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk id fun h => h⟩

theorem complete_four_not_colorable : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  rintro ⟨c⟩
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => c v) (by simp)
  exact c.valid (show (⊤ : SimpleGraph (Fin 4)).Adj i j from hij) e

/-- Triangle: some no-signalling model lets every player win with probability 1/4. -/
theorem quarter_instance_triangle :
    ∃ κ : Kernel (Pl (Fin 3) → Bool) (Pl (Fin 3) → Bool), IsMarkovKernel κ ∧
      NoSig (seesW (⊤ : SimpleGraph (Fin 3))) κ ∧
      (winLaw κ).real {w | ∀ p, w p = true} = 1 / 4 :=
  (quarter_iff_colorable (G := (⊤ : SimpleGraph (Fin 3)))).2 triangle_colorable

/-- Complete graph on four vertices: no no-signalling model does. -/
theorem quarter_instance_complete_four :
    ¬ ∃ κ : Kernel (Pl (Fin 4) → Bool) (Pl (Fin 4) → Bool), IsMarkovKernel κ ∧
      NoSig (seesW (⊤ : SimpleGraph (Fin 4))) κ ∧
      (winLaw κ).real {w | ∀ p, w p = true} = 1 / 4 :=
  fun h => complete_four_not_colorable
    ((quarter_iff_colorable (G := (⊤ : SimpleGraph (Fin 4)))).1 h)

/-- Triangle: some deterministic strategy lets every player win with probability 1/4. -/
theorem strategy_quarter_instance_triangle :
    ∃ f, IsStrategy (seesW (⊤ : SimpleGraph (Fin 3))) f ∧
      (hats (Pl (Fin 3))).real {x | ∀ p, f x p = x p} = 1 / 4 :=
  (strategy_quarter_iff_colorable (G := (⊤ : SimpleGraph (Fin 3)))).2 triangle_colorable

/-- Complete graph on four vertices: no deterministic strategy does. -/
theorem strategy_quarter_instance_complete_four :
    ¬ ∃ f, IsStrategy (seesW (⊤ : SimpleGraph (Fin 4))) f ∧
      (hats (Pl (Fin 4))).real {x | ∀ p, f x p = x p} = 1 / 4 :=
  fun h => complete_four_not_colorable
    ((strategy_quarter_iff_colorable (G := (⊤ : SimpleGraph (Fin 4)))).1 h)

/-- Nobody sees anything (three players): every no-signalling model extends to a full box. -/
theorem extendable_instance_blind :
    R6.H6L.ExtendReader.Extendable (fun _ _ : Fin 3 => False) :=
  (R6.H6L.ExtendReader.extendable_iff_no_obstruction _).2
    ⟨fun ⟨_, _, _, _, _, _, h, _⟩ => h, fun ⟨_, _, _, _, _, h, _⟩ => h⟩

/-- Player 0 sees hats 3 and 4, player 1 sees hat 3, player 2 sees hat 4. -/
def fork (i j : Fin 5) : Prop := (i = 0 ∧ (j = 3 ∨ j = 4)) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4)

/-- For `fork` some no-signalling model on true colourings has no extension to a full box. -/
theorem extendable_instance_fork : ¬ R6.H6L.ExtendReader.Extendable fork := fun h =>
  ((R6.H6L.ExtendReader.extendable_iff_no_obstruction fork).1 h).2
    ⟨0, 1, 2, 3, 4, by simp [fork], by simp [fork], by simp [fork], by simp [fork],
      by simp [fork], by simp [fork]⟩

/-- Three players, all hats summing to 0: four of the eight hat assignments. -/
theorem parity_half_instance :
    2 * (Finset.univ.filter fun x : Fin 3 → ZMod 2 => ∑ k, x k = 0).card = 2 ^ 3 :=
  R3.H3L.Finite.parity_half (by norm_num) 0

end R8.H8B.Probe

#print axioms R8.H8B.Probe.quarter_iff_colorable_nonvacuous
#print axioms R8.H8B.Probe.parity_half_nonvacuous
#print axioms R8.H8B.Probe.quarter_instance_triangle
#print axioms R8.H8B.Probe.quarter_instance_complete_four
#print axioms R8.H8B.Probe.strategy_quarter_instance_triangle
#print axioms R8.H8B.Probe.strategy_quarter_instance_complete_four
#print axioms R8.H8B.Probe.extendable_instance_blind
#print axioms R8.H8B.Probe.extendable_instance_fork
#print axioms R8.H8B.Probe.parity_half_instance
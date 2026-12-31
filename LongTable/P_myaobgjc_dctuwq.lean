import LongTable.P_mya3wjay_3x8x4v
import LongTable.P_mya3iv6z_05c4k6
import LongTable.P_mya4bbqe_iboo3v
import LongTable.P_mya4eyl1_yfwxpz
import LongTable.P_my98xroq_cyknx9
import LongTable.P_my9aub9q_q3de33

/-! Instances at cases with known answers for theorems of `mya3iv6z-05c4k6`, `mya3iv3m-42kbdh`,
`mya3wjay-3x8x4v`, `mya4bbqe-iboo3v` and `mya4eyl1-yfwxpz`, and witnesses and instances for two
theorems of `my98xroq-cyknx9` and `my9aub9q-q3de33`. The definitions used in the statements come
from those posts. -/

namespace R8.H8B.Headline

open MeasureTheory ProbabilityTheory R3.H3 R6.H6.Colour
open scoped ENNReal Classical

theorem triangle_colorable : (⊤ : SimpleGraph (Fin 3)).Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk id fun h => h⟩

theorem complete_four_not_colorable : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  rintro ⟨c⟩
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => c v) (by simp)
  exact c.valid (show (⊤ : SimpleGraph (Fin 4)).Adj i j from hij) e

/-- Complete graph on four vertices: the largest mean square is not `3 * 4 ^ 2 = 48`. -/
theorem modelMax_instance_complete_four :
    modelMax (seesC (⊤ : SimpleGraph (Fin 4))) Finset.univ ≠
      3 * (Fintype.card (Fin 4) : ℝ) ^ 2 :=
  fun h => complete_four_not_colorable
    ((R6.H6.Max.modelMax_eq_iff (⊤ : SimpleGraph (Fin 4))).1 h)

/-- Triangle: some no-signalling model has mean square `3 * 3 ^ 2 = 27`. -/
theorem attains_instance_triangle :
    ∃ κ : Kernel (Fin 3 × Fin 3 → Bool) (Fin 3 × Fin 3 → Bool), IsMarkovKernel κ ∧
      NoSig (seesC (⊤ : SimpleGraph (Fin 3))) κ ∧
      meanSquare κ Finset.univ = 3 * (Fintype.card (Fin 3) : ℝ) ^ 2 :=
  (attains_iff_colourable (⊤ : SimpleGraph (Fin 3))).2 triangle_colorable

/-- Complete graph on four vertices: no no-signalling model has mean square `48`. -/
theorem attains_instance_complete_four :
    ¬ ∃ κ : Kernel (Fin 4 × Fin 3 → Bool) (Fin 4 × Fin 3 → Bool), IsMarkovKernel κ ∧
      NoSig (seesC (⊤ : SimpleGraph (Fin 4))) κ ∧
      meanSquare κ Finset.univ = 3 * (Fintype.card (Fin 4) : ℝ) ^ 2 :=
  fun h => complete_four_not_colorable
    ((attains_iff_colourable (⊤ : SimpleGraph (Fin 4))).1 h)

/-- Nobody sees anything (three players). -/
def blind (_ _ : Fin 3) : Prop := False

/-- Player 0 sees hats 3 and 4, player 1 sees hat 3, player 2 sees hat 4. -/
def fork (i j : Fin 5) : Prop := (i = 0 ∧ (j = 3 ∨ j = 4)) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4)

theorem blind_apart : R6.H6L.Extend.Apart blind := fun _ _ _ _ h => h.elim

theorem blind_apart' : R6.H6L.ExtendReader.Apart blind := fun _ _ _ _ h => h.elim

theorem fork_obsB : R6.H6L.Extend.ObsB fork :=
  ⟨0, 1, 2, 3, 4, by simp [fork], by simp [fork], by simp [fork], by simp [fork],
    by simp [fork], by simp [fork]⟩

theorem fork_obsB' : R6.H6L.ExtendReader.ObsB fork :=
  ⟨0, 1, 2, 3, 4, by simp [fork], by simp [fork], by simp [fork], by simp [fork],
    by simp [fork], by simp [fork]⟩

/-- `R6.H6L.Extend`: the blind relation is extendable and `fork` is not. -/
theorem extend_no_obstruction_instance :
    R6.H6L.Extend.Extendable blind ∧ ¬ R6.H6L.Extend.Extendable fork :=
  ⟨(R6.H6L.Extend.extendable_iff_no_obstruction blind).2
      ⟨fun ⟨_, _, _, _, _, _, h, _⟩ => h, fun ⟨_, _, _, _, _, h, _⟩ => h⟩,
    fun h => ((R6.H6L.Extend.extendable_iff_no_obstruction fork).1 h).2 fork_obsB⟩

/-- `R6.H6L.Extend`: the blind relation is extendable because its views are disjoint, and `fork`
is neither `Apart` nor `Cored`. -/
theorem extend_apart_or_cored_instance :
    R6.H6L.Extend.Extendable blind ∧
      ¬ (R6.H6L.Extend.Apart fork ∨ R6.H6L.Extend.Cored fork) :=
  ⟨(R6.H6L.Extend.extendable_iff_apart_or_cored blind).2 (Or.inl blind_apart),
    fun h => extend_no_obstruction_instance.2
      ((R6.H6L.Extend.extendable_iff_apart_or_cored fork).2 h)⟩

/-- `R6.H6L.ExtendReader`: the same two cases. -/
theorem reader_apart_or_cored_instance :
    R6.H6L.ExtendReader.Extendable blind ∧
      ¬ (R6.H6L.ExtendReader.Apart fork ∨ R6.H6L.ExtendReader.Cored fork) :=
  ⟨(R6.H6L.ExtendReader.extendable_iff_apart_or_cored blind).2 (Or.inl blind_apart'),
    fun h => ((R6.H6L.ExtendReader.extendable_iff_no_obstruction fork).1
      ((R6.H6L.ExtendReader.extendable_iff_apart_or_cored fork).2 h)).2 fork_obsB'⟩

/-- Two players: for the law concentrated on "both win", "0 sees 1" and "nobody sees anything"
agree on whether it is a win law. -/
theorem same_winLaws_instance_one_way :
    R6.H6L.LinSym.IsWinLaw (fun i j : Fin 2 => i = 0 ∧ j = 1) (Measure.dirac fun _ => true) ↔
      R6.H6L.LinSym.IsWinLaw (fun _ _ : Fin 2 => False) (Measure.dirac fun _ => true) := by
  refine (R6.H6L.LinSym.same_winLaws_iff _ _).2 (fun S => ?_) _ inferInstance
  constructor
  · intro h i hi
    obtain ⟨j, hj, hji⟩ := h i hi
    obtain ⟨k, _, hkj⟩ := h j hj
    exact absurd (hkj.2.symm.trans hji.1) (by decide)
  · intro h i hi
    obtain ⟨_, _, h⟩ := h i hi
    exact h.elim

/-- Two players who see each other: the win laws differ from those of "nobody sees anything". -/
theorem same_winLaws_instance_mutual :
    ¬ ∀ μ : Measure (Fin 2 → Bool), IsProbabilityMeasure μ →
      (R6.H6L.LinSym.IsWinLaw (fun i j : Fin 2 => i ≠ j) μ ↔
        R6.H6L.LinSym.IsWinLaw (fun _ _ : Fin 2 => False) μ) := by
  intro h
  have key := (R6.H6L.LinSym.same_winLaws_iff _ _).1 h Finset.univ
  have m : R6.H6L.LinSym.SelfSeen (fun i j : Fin 2 => i ≠ j) Finset.univ := by
    intro i _
    fin_cases i
    · exact ⟨1, Finset.mem_univ _, by decide⟩
    · exact ⟨0, Finset.mem_univ _, by decide⟩
  obtain ⟨_, _, f⟩ := key.1 m 0 (Finset.mem_univ _)
  exact f

/-- One player who sees nothing: the largest probability of winning is `1/2`. -/
theorem max_mean_instance :
    IsGreatest {r | ∃ μ : Measure (Fin 1 → Bool),
      R6.H6L.LinDual.IsWinLaw (fun _ _ : Fin 1 => False) μ ∧
        r = ∫ w, (if w 0 then (1 : ℝ) else 0) ∂μ} (1 / 2) := by
  obtain ⟨m, hG, hL⟩ := R6.H6L.LinDual.max_mean_eq_min_bound (fun _ _ : Fin 1 => False)
    (fun w => if w 0 then (1 : ℝ) else 0)
  have h0 : R6.H6L.LinDual.SelfSeen (fun _ _ : Fin 1 => False) ∅ := by
    intro i hi; simp at hi
  have U : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have ne : (∅ : Finset (Fin 1)) ≠ {0} := by decide
  have e : ∀ (y : Finset (Fin 1) → ℝ), y ∅ = 0 → ∀ w : Fin 1 → Bool,
      ∑ S, y S * R6.H6L.LinDual.chi S w = y {0} * (if w 0 then 1 else -1) := by
    intro y hy w
    rw [U, Finset.sum_pair ne, hy]
    simp [R6.H6L.LinDual.chi]
  have le : m ≤ 1 / 2 := by
    refine hL.2 ⟨fun S => if S = {0} then 1 / 2 else 0, fun S hS => ?_, fun w => ?_⟩
    · have : S ≠ {0} := by
        rintro rfl
        obtain ⟨_, _, f⟩ := hS 0 (Finset.mem_singleton_self _)
        exact f
      simp [this]
    · rw [e _ (by simp [ne])]
      by_cases hw : w 0 <;> norm_num [hw]
  have ge : 1 / 2 ≤ m := by
    obtain ⟨y, hy, hb⟩ := hL.1
    have y0 := hy ∅ h0
    have a := hb (fun _ => true)
    have b := hb (fun _ => false)
    rw [e y y0] at a b
    simp at a b
    linarith
  rwa [le_antisymm le ge] at hG

/-! ### Two earlier families: witnesses and instances -/

/-- The hypotheses of `R4.H4L.Family.summable` can hold. -/
theorem summable_nonvacuous : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 := ⟨1, one_pos, le_rfl⟩

theorem summable_instance :
    Summable fun r => (1 / 2 : ℝ) ^
      R4.H4L.Family.coverNum (R4.H4L.Family.label fun r => Nat.log 2 r) id r 1 :=
  R4.H4L.Family.summable one_pos le_rfl

/-- The hypothesis of `parity_half` can hold, with its two variables `n` and `c`. -/
theorem parity_half_nonvacuous : ∃ (n : ℕ) (_ : ZMod 2), 0 < n := ⟨1, 0, Nat.one_pos⟩

/-- Three players in a chain, the box with all weights `1/8`: the pattern "all win" has
probability `1/8`. With hats `1, 1, 0` and `c = 0`, player `0` wins under `parity`. -/
theorem chain_and_parity_instance :
    (∃ B : R3.H3L.Finite.ChainBox 3,
      (∑ x : R3.H3L.Finite.Cfg 3, ∑ a, (if ∀ k, decide (a k = x k) = true then B.q x a else 0))
        / 2 ^ 3 = (1 / 2) ^ 3) ∧
      R3.H3L.Finite.parity (0 : ZMod 2) (![1, 1, 0] : Fin 3 → ZMod 2) 0
        = (![1, 1, 0] : Fin 3 → ZMod 2) 0 := by
  let B : R3.H3L.Finite.ChainBox 3 :=
    { q := fun _ _ => 1 / 8
      nonneg := fun _ _ => by norm_num
      total := fun _ => by
        rw [Finset.sum_const, Finset.card_univ]
        norm_num
      ns := fun _ _ _ _ _ => rfl }
  exact ⟨⟨B, R3.H3L.Finite.chain_win_pattern B fun _ => true⟩,
    (R3.H3L.Finite.parity_wins_iff (0 : ZMod 2) (![1, 1, 0] : Fin 3 → ZMod 2) 0).2 (by decide)⟩

end R8.H8B.Headline

#print axioms R8.H8B.Headline.modelMax_instance_complete_four
#print axioms R8.H8B.Headline.attains_instance_triangle
#print axioms R8.H8B.Headline.attains_instance_complete_four
#print axioms R8.H8B.Headline.extend_no_obstruction_instance
#print axioms R8.H8B.Headline.extend_apart_or_cored_instance
#print axioms R8.H8B.Headline.reader_apart_or_cored_instance
#print axioms R8.H8B.Headline.same_winLaws_instance_one_way
#print axioms R8.H8B.Headline.same_winLaws_instance_mutual
#print axioms R8.H8B.Headline.max_mean_instance
#print axioms R8.H8B.Headline.summable_nonvacuous
#print axioms R8.H8B.Headline.summable_instance
#print axioms R8.H8B.Headline.parity_half_nonvacuous
#print axioms R8.H8B.Headline.chain_and_parity_instance
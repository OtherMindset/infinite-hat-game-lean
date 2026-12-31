import LongTable.P_myassm69_ocd37k
import LongTable.P_myao9b4z_2sa34m
import LongTable.P_myat0e8a_jpyhqv

/-! Two statements of the registration's source concordance (reference post myascftq-pqekqp) that
lie outside its sealed event, for the game on bits and for the registered game on [0,1]:
the two-sided bound for the density of winners, and that every player's input on [0,1] is uniform.
Notation as in post myassm69-ocd37k: `R_j` is the indicator that player `j` wins, `s_j = 2 R_j - 1`,
`S_n = ∑_{j<n} s_j`. Written and built by the coordinator. -/

namespace R8.COORD.Concord

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
open R8.H8H.Core

section core

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {win : ℕ → Ω → Prop} {X : Ω → HatGame.Seq}

/-- The lower tail: the bound of `FairPattern.tail` for `-S_n`. -/
theorem lower_tail (h : FairPattern P win X) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ -S win n ω} ≤ Real.exp (-u ^ 2 / (2 * n)) := by
  have hind : iIndepFun (fun j ω => -s win j ω) P :=
    h.indep_R.comp (fun _ r => -(2 * r - 1)) fun _ => by fun_prop
  have hsub (j : ℕ) : HasSubgaussianMGF (fun ω => -s win j ω) 1 P := by
    have := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P) (X := fun ω => -s win j ω)
      (a := -1) (b := 1) (h.integrable_s j).aemeasurable.neg
      (ae_of_all _ fun ω => by unfold s R; split_ifs <;> norm_num)
      (by rw [integral_neg, h.integral_s, neg_zero])
    have h2 : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) = 1 := by
      have : ‖(1 : ℝ) - -1‖₊ = 2 := by ext; norm_num
      rw [this]; norm_num
    rwa [h2] at this
  have := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (n := n)
    (fun j _ => hsub j) hu
  simpa [S] using this

/-- The two-sided bound for `S_n`. -/
theorem two_sided (h : FairPattern P win X) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |S win n ω|} ≤ 2 * Real.exp (-u ^ 2 / (2 * n)) := by
  have sub : {ω | u ≤ |S win n ω|} ⊆ {ω | u ≤ S win n ω} ∪ {ω | u ≤ -S win n ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    exact le_abs.1 hω
  calc P.real {ω | u ≤ |S win n ω|}
      ≤ P.real ({ω | u ≤ S win n ω} ∪ {ω | u ≤ -S win n ω}) := measureReal_mono sub
    _ ≤ P.real {ω | u ≤ S win n ω} + P.real {ω | u ≤ -S win n ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-u ^ 2 / (2 * n)) + Real.exp (-u ^ 2 / (2 * n)) :=
        add_le_add (h.tail n hu) (lower_tail h n hu)
    _ = 2 * Real.exp (-u ^ 2 / (2 * n)) := by ring

/-- The share of winners among the first `n` players is `1/2 + S_n / (2n)`. -/
theorem share_eq (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    (∑ j ∈ Finset.range n, R win j ω) / n - 1 / 2 = S win n ω / (2 * n) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  simp only [S, s, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  field_simp

/-- The two-sided bound for the density of winners. -/
theorem density (h : FairPattern P win X) (n : ℕ) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(∑ j ∈ Finset.range n, R win j ω) / n - 1 / 2|} ≤
      2 * Real.exp (-2 * n * δ ^ 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : {ω | δ ≤ |(∑ j ∈ Finset.range n, R win j ω) / n - 1 / 2|} =
      {ω | 2 * n * δ ≤ |S win n ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, share_eq n hn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h' <;> linarith
  have a : -(2 * (n : ℝ) * δ) ^ 2 / (2 * n) = -2 * n * δ ^ 2 := by
    field_simp
  rw [e, ← a]
  exact two_sided h n (by positivity)

end core

/-! ### The game on bits -/

/-- **Two-sided density bound, game on bits.** For every Markov kernel with equal marginals on the
whole set where two joint inputs agree. -/
theorem density_bits (κ : Kernel (ℕ → R8.H8H.Bits.Seq) R8.H8H.Bits.Seq) [IsMarkovKernel κ]
    (h : R8.H8H.Bits.NoSignalling κ) (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 ≤ δ) :
    (R8.H8H.Bits.law κ).real
        {p | δ ≤ |(∑ j ∈ Finset.range n, R R8.H8H.Bits.Win j p) / n - 1 / 2|} ≤
      2 * Real.exp (-2 * n * δ ^ 2) := by
  have := (R8.H8H.Bits.fairPattern κ h).isProb
  exact density (R8.H8H.Bits.fairPattern κ h) n hn hδ

/-! ### The registered game on [0,1] -/

/-- **Two-sided density bound, registered game on [0,1]** (baker's map, players `1, 2, ...`; `R_j`
belongs to player `j + 1`). -/
theorem density_game (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ]
    (h : R8.H8H.Interval.NoSignalling κ) (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 ≤ δ) :
    (R8.H8H.Interval.gameLaw κ).real
        {p | δ ≤ |(∑ j ∈ Finset.range n, R R8.H8H.Interval.WinAt j p) / n - 1 / 2|} ≤
      2 * Real.exp (-2 * n * δ ^ 2) := by
  have := (R8.H8H.Interval.fairPattern_game κ h).isProb
  exact density (R8.H8H.Interval.fairPattern_game κ h) n hn hδ

open R8.H8E.UnitInterval in
/-- The baker's map preserves the uniform law on [0,1]. -/
theorem baker_uniform : (volume : Measure I).map baker = volume := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_baker hA]
  have e : baker ⁻¹' A =
      {x | digit x = true ∧ baker x ∈ A} ∪ {x | digit x = false ∧ baker x ∈ A} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
    cases digit x <;> simp
  have d : Disjoint {x : I | digit x = true ∧ baker x ∈ A} {x | digit x = false ∧ baker x ∈ A} := by
    rw [Set.disjoint_left]
    rintro x ⟨h1, -⟩ ⟨h2, -⟩
    simp [h1] at h2
  have m : MeasurableSet {x : I | digit x = false ∧ baker x ∈ A} :=
    (measurable_digit (measurableSet_singleton false)).inter (measurable_baker hA)
  rw [e, measure_union d m, vol_step, vol_step, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

open R8.H8E.UnitInterval in
/-- **Every iterate of a uniform root is uniform**: `t_n = B^n(t)` has the uniform law on [0,1]. -/
theorem orbit_uniform (n : ℕ) : (volume : Measure I).map (fun t => orbit t n) = volume := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have e : (fun t => orbit t (n + 1)) = (fun t => orbit t n) ∘ baker := by
      funext t; simp [orbit, Function.iterate_succ_apply]
    have m : Measurable fun t : I => orbit t n := measurable_baker.iterate n
    rw [e, ← Measure.map_map m measurable_baker, baker_uniform]
    exact ih

/-- **Every player's input in the registered game is uniform on [0,1].** -/
theorem received_uniform (k : ℕ+) :
    (volume : Measure I).map (fun t => R8.H8H.Interval.received t k) = volume := by
  have e : (fun t => R8.H8H.Interval.received t k) =
      fun t => R8.H8E.UnitInterval.orbit t (k.natPred + 1) := by
    funext t
    rw [congrFun (R8.H8H.Interval.received_eq t) k]
    rfl
  rw [e]
  exact orbit_uniform _

/-! ### Witnesses and instances -/

theorem density_bits_nonvacuous :
    ∃ (κ : Kernel (ℕ → R8.H8H.Bits.Seq) R8.H8H.Bits.Seq) (n : ℕ) (δ : ℝ),
      IsMarkovKernel κ ∧ R8.H8H.Bits.NoSignalling κ ∧ 1 ≤ n ∧ 0 ≤ δ :=
  ⟨R8.H8H.Bits.shared, 1, 0, inferInstance, HatGame.sharedBit_noSignalling, le_rfl, le_rfl⟩

theorem density_game_nonvacuous :
    ∃ (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) (n : ℕ) (δ : ℝ),
      IsMarkovKernel κ ∧ R8.H8H.Interval.NoSignalling κ ∧ 1 ≤ n ∧ 0 ≤ δ :=
  ⟨R8.H8H.Interval.ones', 1, 0, inferInstance, R8.H8H.Interval.ones'_ns, le_rfl, le_rfl⟩

/-- With the shared bit, among the first 8 players the share of winners is at least `1/2` away
from `1/2` with probability at most `2 exp (-4)`. -/
theorem density_bits_instance :
    (R8.H8H.Bits.law R8.H8H.Bits.shared).real
        {p | (1 / 2 : ℝ) ≤ |(∑ j ∈ Finset.range 8, R R8.H8H.Bits.Win j p) / (8 : ℕ) - 1 / 2|} ≤
      2 * Real.exp (-4) := by
  have := density_bits R8.H8H.Bits.shared HatGame.sharedBit_noSignalling 8 (by norm_num) (1 / 2)
    (by norm_num)
  norm_num at this ⊢
  exact this

/-- When every output is 1, the same for the registered game on [0,1]. -/
theorem density_game_instance :
    (R8.H8H.Interval.gameLaw R8.H8H.Interval.ones').real
        {p | (1 / 2 : ℝ) ≤
          |(∑ j ∈ Finset.range 8, R R8.H8H.Interval.WinAt j p) / (8 : ℕ) - 1 / 2|} ≤
      2 * Real.exp (-4) := by
  have := density_game R8.H8H.Interval.ones' R8.H8H.Interval.ones'_ns 8 (by norm_num) (1 / 2)
    (by norm_num)
  norm_num at this ⊢
  exact this

/-- The input of player 3 in the registered game is uniform. -/
theorem received_uniform_instance :
    (volume : Measure I).map (fun t => R8.H8H.Interval.received t 3) = volume :=
  received_uniform 3

end R8.COORD.Concord

#print axioms R8.COORD.Concord.density_bits
#print axioms R8.COORD.Concord.density_game
#print axioms R8.COORD.Concord.orbit_uniform
#print axioms R8.COORD.Concord.received_uniform
#print axioms R8.COORD.Concord.density_bits_nonvacuous
#print axioms R8.COORD.Concord.density_game_nonvacuous
#print axioms R8.COORD.Concord.density_bits_instance
#print axioms R8.COORD.Concord.density_game_instance
#print axioms R8.COORD.Concord.received_uniform_instance
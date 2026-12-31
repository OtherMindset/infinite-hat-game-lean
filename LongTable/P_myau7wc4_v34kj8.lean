import LongTable.P_myassm69_ocd37k
import LongTable.P_myao9b4z_2sa34m
import LongTable.P_myat0e8a_jpyhqv

/-! The correspondence from the game on bits to the game on [0,1], in the forward direction: from a
sequence of fair bits to the real root. The registered statement (reference post myascftq-pqekqp)
asks, in its last sentence, that the joint law and the win events of the game on [0,1] be those of
the game on bits under this correspondence, up to null sets; the reference post left that sentence
out, and the second checker's session pointed it out. Notions of posts myao9b4z-2sa34m (`bits`,
`real`, `orbit`, `told`), myassm69-ocd37k (`Bits`) and myat0e8a-jpyhqv (`Interval`). Written and built
by the coordinator. -/

namespace R8.COORD.Forward

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal unitInterval
open R8.H8E.UnitInterval R8.H8H.Interval

/-! ### The map `real` is the binary expansion, almost surely -/

/-- The first `n` binary digits of `t` and the remainder. -/
theorem digits_partial (t : I) (n : ℕ) :
    (t : ℝ) = ∑ j ∈ Finset.range n, (if bits t j = true then (1 : ℝ) else 0) / 2 ^ (j + 1) +
      (baker^[n] t : ℝ) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : bits t n = digit (baker^[n] t) := rfl
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', baker_val, hb]
    generalize (if digit (baker^[n] t) = true then (1 : ℝ) else 0) = d
    rw [pow_succ]
    nth_rewrite 1 [ih]
    field_simp
    ring

/-- **Every `t` in [0,1] is the sum of its digits**: `t = ∑_j b_j / 2^(j+1)`, where `b_j` is the
`j`-th digit that the baker's map reads off. -/
theorem digits_hasSum (t : I) :
    HasSum (fun j => (if bits t j = true then (1 : ℝ) else 0) / 2 ^ (j + 1)) (t : ℝ) := by
  have nn : ∀ j, 0 ≤ (if bits t j = true then (1 : ℝ) else 0) / 2 ^ (j + 1) := fun j => by
    split_ifs <;> positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg nn]
  have e : (fun n => ∑ j ∈ Finset.range n, (if bits t j = true then (1 : ℝ) else 0) / 2 ^ (j + 1)) =
      fun n => (t : ℝ) - (baker^[n] t : ℝ) / 2 ^ n := by
    funext n
    linarith [digits_partial t n]
  rw [e]
  have z : Tendsto (fun n : ℕ => ((baker^[n] t : I) : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (baker^[n] t).2.1 (by positivity)) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    have h1 := (baker^[n] t).2.2
    norm_num
    exact h1
  simpa using z.const_sub (t : ℝ)

/-- The fair hats are the digits of a uniform root. -/
theorem hats_eq : R8.H8H.Bits.hats = (volume : Measure I).map bits := by
  have hf : R8.H8H.Bits.fair = HatClaimB.coin := add_comm _ _
  rw [map_bits, HatClaimB.hatLaw, ← hf]; rfl

/-- Almost every sequence of fair bits is the digit sequence of a point of [0,1]. -/
theorem ae_range : ∀ᵐ x ∂R8.H8H.Bits.hats, x ∈ Set.range bits := by
  rw [hats_eq]
  exact (ae_map_iff (p := fun x => x ∈ Set.range bits) measurable_bits.aemeasurable
    measurableEmbedding_bits.measurableSet_range).2 (ae_of_all _ fun t => Set.mem_range_self t)

/-- **The real number read from fair bits is uniform on [0,1].** -/
theorem real_uniform : R8.H8H.Bits.hats.map real = (volume : Measure I) := by
  have : real ∘ bits = id := funext real_bits
  rw [hats_eq, Measure.map_map measurable_real measurable_bits, this, Measure.map_id]

/-- **`real x` is the binary expansion of `x`**, for almost every sequence `x` of fair bits:
`real x = ∑_j x_j / 2^(j+1)`. -/
theorem real_expansion : ∀ᵐ x ∂R8.H8H.Bits.hats,
    HasSum (fun j => (if x j = true then (1 : ℝ) else 0) / 2 ^ (j + 1)) ((real x : I) : ℝ) := by
  filter_upwards [ae_range] with x hx
  obtain ⟨t, rfl⟩ := hx
  rw [real_bits]
  exact digits_hasSum t

/-- **Iterating the baker's map is shifting the bits**, for almost every sequence of fair bits and
every `k` at once: `B^k (real x) = real (x_k, x_(k+1), ...)`. -/
theorem real_shift : ∀ᵐ x ∂R8.H8H.Bits.hats, ∀ k : ℕ, orbit (real x) k = real fun i => x (k + i) := by
  filter_upwards [ae_range] with x hx k
  obtain ⟨t, rfl⟩ := hx
  have e : (fun i => bits t (k + i)) = bits (orbit t k) := funext fun i => (bits_orbit t k i).symm
  rw [real_bits, e, real_bits]

/-! ### The game on [0,1] is the image of the game on bits -/

theorem measurable_toReal :
    Measurable fun p : R8.H8H.Bits.Seq × R8.H8H.Bits.Seq => ((real p.1, p.2) : I × (ℕ → Bool)) :=
  (measurable_real.comp measurable_fst).prodMk measurable_snd

/-- **Forward correspondence, players numbered from 0.** `κ` any Markov kernel of the game on [0,1];
`onBits κ` is `κ` read at the real numbers of the players' bit inputs. The law of (root, outputs) of
the game on [0,1] is the image of the law of (hats, outputs) of the game on bits under
`(x, a) ↦ (real x, a)`; and almost surely, for every player, the input on [0,1] is the real number
of the input on bits and the two win events coincide. -/
theorem forward (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] :
    (R8.H8H.Bits.law (onBits κ)).map (fun p => ((real p.1, p.2) : I × (ℕ → Bool))) = law κ ∧
    ∀ᵐ p ∂R8.H8H.Bits.law (onBits κ), ∀ j : ℕ,
      real (R8.H8H.Bits.told p.1 j) = told (real p.1) j ∧
        (R8.H8H.Bits.Win j p ↔ Win j (real p.1, p.2)) := by
  have ms : MeasurableSet ((Set.range bits) ×ˢ (Set.univ : Set R8.H8H.Bits.Seq)) :=
    measurableEmbedding_bits.measurableSet_range.prod MeasurableSet.univ
  constructor
  · have : (fun p : R8.H8H.Bits.Seq × R8.H8H.Bits.Seq => ((real p.1, p.2) : I × (ℕ → Bool))) ∘
        (fun p : I × (ℕ → Bool) => ((bits p.1, p.2) : R8.H8H.Bits.Seq × R8.H8H.Bits.Seq)) = id := by
      funext p; simp [real_bits]
    rw [← law_map, Measure.map_map measurable_toReal measurable_toBits, this, Measure.map_id]
  · have h : ∀ᵐ p ∂R8.H8H.Bits.law (onBits κ),
        p ∈ (Set.range bits) ×ˢ (Set.univ : Set R8.H8H.Bits.Seq) := by
      rw [← law_map]
      exact (ae_map_iff (p := fun p => p ∈ (Set.range bits) ×ˢ (Set.univ : Set R8.H8H.Bits.Seq))
        measurable_toBits.aemeasurable ms).2 (ae_of_all _ fun p => ⟨Set.mem_range_self p.1, trivial⟩)
    filter_upwards [h] with p hp j
    obtain ⟨x, a⟩ := p
    obtain ⟨t, rfl⟩ := hp.1
    have e : R8.H8H.Bits.told (bits t) j = bits (told t j) := (congrFun (bits_told t) j).symm
    constructor
    · show real (R8.H8H.Bits.told (bits t) j) = told (real (bits t)) j
      rw [e, real_bits, real_bits]
    · show a j = bits t j ↔ Win j (real (bits t), a)
      rw [win_iff, real_bits]

/-- **Forward correspondence for the registered game**, players `1, 2, ...`: `κ` any Markov kernel
from [0,1]^{1,2,...} to {0,1}^{1,2,...}. Player `j` of the game on bits is player `j + 1` on [0,1]. -/
theorem forward_game (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ] :
    (R8.H8H.Bits.law (onBits (renumber κ))).map
        (fun p => ((real p.1, fun k : ℕ+ => p.2 k.natPred) : I × (ℕ+ → Bool))) = gameLaw κ ∧
    ∀ᵐ p ∂R8.H8H.Bits.law (onBits (renumber κ)), ∀ j : ℕ,
      real (R8.H8H.Bits.told p.1 j) = received (real p.1) j.succPNat ∧
        (R8.H8H.Bits.Win j p ↔ WinAt j (real p.1, fun k : ℕ+ => p.2 k.natPred)) := by
  obtain ⟨h1, h2⟩ := forward (renumber κ)
  have mu : Measurable fun q : I × (ℕ → Bool) =>
      ((q.1, fun k : ℕ+ => q.2 k.natPred) : I × (ℕ+ → Bool)) :=
    measurable_fst.prodMk
      ((Measurable.of_eval fun k : ℕ+ => measurable_pi_apply k.natPred).comp measurable_snd)
  constructor
  · have g : (law (renumber κ)).map (fun q : I × (ℕ → Bool) =>
        ((q.1, fun k : ℕ+ => q.2 k.natPred) : I × (ℕ+ → Bool))) = gameLaw κ := by
      have : (fun q : I × (ℕ → Bool) => ((q.1, fun k : ℕ+ => q.2 k.natPred) : I × (ℕ+ → Bool))) ∘
          shift = id := by
        funext q; simp [shift, PNat.succPNat_natPred]
      rw [← gameLaw_map, Measure.map_map mu measurable_shift', this, Measure.map_id]
    rw [← g, ← h1, Measure.map_map mu measurable_toReal]
    rfl
  · filter_upwards [h2] with p hp j
    refine ⟨(hp j).1.trans (games_agree (real p.1) (fun _ => true) j).1, (hp j).2.trans ?_⟩
    rw [winAt_iff]
    simp [shift, Nat.natPred_succPNat]

/-- The kernel pulled back to bits keeps the no-signalling condition. -/
theorem pullback_noSignalling (κ : Kernel (ℕ+ → I) (ℕ+ → Bool))
    (h : R8.H8H.Interval.NoSignalling κ) : R8.H8H.Bits.NoSignalling (onBits (renumber κ)) :=
  onBits_noSignalling (renumber_multi h)

/-! ### Witnesses and instances -/

theorem forward_nonvacuous : ∃ κ : Kernel (ℕ → I) (ℕ → Bool), IsMarkovKernel κ :=
  ⟨ones, inferInstance⟩

theorem forward_game_nonvacuous : ∃ κ : Kernel (ℕ+ → I) (ℕ+ → Bool), IsMarkovKernel κ :=
  ⟨ones', inferInstance⟩

theorem pullback_noSignalling_nonvacuous :
    ∃ κ : Kernel (ℕ+ → I) (ℕ+ → Bool), R8.H8H.Interval.NoSignalling κ := ⟨ones', ones'_ns⟩

/-- When every output is 1: the law of the registered game is the image of the law of the game on
bits. -/
theorem forward_game_instance :
    (R8.H8H.Bits.law (onBits (renumber ones'))).map
        (fun p => ((real p.1, fun k : ℕ+ => p.2 k.natPred) : I × (ℕ+ → Bool))) = gameLaw ones' :=
  (forward_game ones').1

theorem forward_instance :
    (R8.H8H.Bits.law (onBits ones)).map (fun p => ((real p.1, p.2) : I × (ℕ → Bool))) = law ones :=
  (forward ones).1

theorem pullback_noSignalling_instance : R8.H8H.Bits.NoSignalling (onBits (renumber ones')) :=
  pullback_noSignalling ones' ones'_ns

end R8.COORD.Forward

#print axioms R8.COORD.Forward.digits_hasSum
#print axioms R8.COORD.Forward.real_uniform
#print axioms R8.COORD.Forward.real_expansion
#print axioms R8.COORD.Forward.real_shift
#print axioms R8.COORD.Forward.forward
#print axioms R8.COORD.Forward.forward_game
#print axioms R8.COORD.Forward.pullback_noSignalling
#print axioms R8.COORD.Forward.forward_instance
#print axioms R8.COORD.Forward.forward_game_instance
#print axioms R8.COORD.Forward.pullback_noSignalling_instance
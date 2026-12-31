import LongTable.P_myau7wc4_v34kj8
import LongTable.P_myassm69_ocd37k
import LongTable.P_myat0e8a_jpyhqv
import LongTable.P_myao9b4z_2sa34m

/-! Two statements that complete the comparison with the registered statement (reference posts
myascftq-pqekqp and myau8hs1-bgd71v), proposed by the second checker after the other family's
reading of the registration's text.

1. The signed partial sums `S n` are integrable, for the game on bits and for the game on [0,1].
2. The forward correspondence of post myau7wc4-v34kj8 with the binary series itself,
   `ser x = ∑_j x_j / 2^(j+1)`, in place of the map `real`: the kernel pulled back along `ser`
   keeps the agreement-set condition, the law of the game on [0,1] is the image of the law of the
   game on bits under `(x, a) ↦ (ser x, a)`, and almost surely inputs and win events correspond.

`ser x` is the sum of the series for every `x` (`ser_hasSum`); `real` and `ser` agree on every digit
sequence, hence almost surely on a sequence of fair bits and on all its shifts at once.
Written and built by the coordinator. -/

namespace R8.COORD.Series

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal unitInterval
open R8.H8E.UnitInterval R8.H8H.Interval R8.COORD.Forward

/-! ### Integrable partial sums -/

/-- Game on bits: the signed partial sum `S n` is integrable. -/
theorem integrable_S_bits (κ : Kernel (ℕ → R8.H8H.Bits.Seq) R8.H8H.Bits.Seq) [IsMarkovKernel κ]
    (h : R8.H8H.Bits.NoSignalling κ) (n : ℕ) :
    Integrable (R8.H8H.Core.S R8.H8H.Bits.Win n) (R8.H8H.Bits.law κ) :=
  (R8.H8H.Bits.registered_clauses κ h).2.1.1.integrable n

/-- Game on [0,1]: the signed partial sum `S n` is integrable. -/
theorem integrable_S_game (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ]
    (h : R8.H8H.Interval.NoSignalling κ) (n : ℕ) :
    Integrable (R8.H8H.Core.S WinAt n) (gameLaw κ) :=
  (registered_game κ h).2.1.1.integrable n

/-! ### The binary series -/

/-- The `j`-th term of the series. -/
noncomputable def term (x : ℕ → Bool) (j : ℕ) : ℝ := (if x j = true then (1 : ℝ) else 0) / 2 ^ (j + 1)

lemma term_nonneg (x : ℕ → Bool) (j : ℕ) : 0 ≤ term x j := by
  unfold term; split_ifs <;> positivity

lemma term_le (x : ℕ → Bool) (j : ℕ) : term x j ≤ (1 / 2 : ℝ) ^ (j + 1) := by
  unfold term
  rw [one_div_pow]
  split_ifs
  · exact le_rfl
  · rw [zero_div]; positivity

lemma summable_half : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) :=
  (summable_nat_add_iff 1).2 summable_geometric_two

lemma summable_term (x : ℕ → Bool) : Summable (term x) :=
  Summable.of_nonneg_of_le (term_nonneg x) (term_le x) summable_half

lemma tsum_term_le (x : ℕ → Bool) : ∑' j, term x j ≤ 1 := by
  have h : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) = 1 := by
    have e : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) = fun j => (1 / 2) * (1 / 2) ^ j := by
      funext j; rw [pow_succ, mul_comm]
    rw [e, tsum_mul_left, tsum_geometric_two]; norm_num
  exact ((summable_term x).tsum_le_tsum (term_le x) summable_half).trans_eq h

/-- The binary series `∑_j x_j / 2^(j+1)` as a point of [0,1]. -/
noncomputable def ser (x : ℕ → Bool) : I :=
  ⟨∑' j, term x j, tsum_nonneg (term_nonneg x), tsum_term_le x⟩

/-- `ser x` is the sum of the series, for every `x`. -/
theorem ser_hasSum (x : ℕ → Bool) :
    HasSum (fun j => (if x j = true then (1 : ℝ) else 0) / 2 ^ (j + 1)) ((ser x : I) : ℝ) :=
  (summable_term x).hasSum

lemma measurable_term (j : ℕ) : Measurable fun x : ℕ → Bool => term x j :=
  (measurable_of_countable fun b : Bool => (if b = true then (1 : ℝ) else 0) / 2 ^ (j + 1)).comp
    (measurable_pi_apply j)

/-- The series is a measurable map from bit sequences to [0,1]. -/
theorem measurable_ser : Measurable ser := by
  refine Measurable.subtype_mk ?_
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (x : ℕ → Bool) => ∑ j ∈ Finset.range n, term x j)
    (fun n => Finset.measurable_fun_sum _ fun j _ => measurable_term j) ?_
  exact tendsto_pi_nhds.2 fun x => (summable_term x).hasSum.tendsto_sum_nat

/-- On the digit sequence of a point the series returns the point. -/
theorem ser_bits (t : I) : ser (bits t) = t :=
  Subtype.ext (digits_hasSum t).tsum_eq

lemma ser_real_of_range {x : ℕ → Bool} (hx : x ∈ Set.range bits) :
    ser x = real x ∧ ∀ j, ser (R8.H8H.Bits.told x j) = real (R8.H8H.Bits.told x j) := by
  obtain ⟨t, rfl⟩ := hx
  refine ⟨by rw [ser_bits, real_bits], fun j => ?_⟩
  have e : R8.H8H.Bits.told (bits t) j = bits (told t j) := (congrFun (bits_told t) j).symm
  rw [e, ser_bits, real_bits]

/-- For almost every sequence of fair bits, the series and the map `real` agree on the sequence
and on the inputs of all players at once. -/
theorem ser_eq_real : ∀ᵐ x ∂R8.H8H.Bits.hats,
    ser x = real x ∧ ∀ j, ser (R8.H8H.Bits.told x j) = real (R8.H8H.Bits.told x j) := by
  filter_upwards [ae_range] with x hx using ser_real_of_range hx

/-! ### The kernel pulled back along the series -/

lemma measurable_sers : Measurable fun (y : ℕ → R8.H8H.Bits.Seq) (j : ℕ) => ser (y j) :=
  Measurable.of_eval fun j => measurable_ser.comp (measurable_pi_apply j)

/-- The kernel on bits that reads each player's bits through the binary series. -/
noncomputable def onSer (κ : Kernel (ℕ → I) (ℕ → Bool)) :
    Kernel (ℕ → R8.H8H.Bits.Seq) R8.H8H.Bits.Seq :=
  κ.comap _ measurable_sers

instance (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] : IsMarkovKernel (onSer κ) := by
  unfold onSer; infer_instance

lemma onSer_noSignalling {κ : Kernel (ℕ → I) (ℕ → Bool)} (h : MultiPartyNS κ) :
    R8.H8H.Bits.NoSignalling (onSer κ) := by
  intro z w
  have hsub : {j | z j = w j} ⊆ {j | ser (z j) = ser (w j)} := fun j hj => congrArg ser hj
  have hc : (Set.domRestrict {j | z j = w j} : R8.H8H.Bits.Seq → _) =
      Set.domRestrict₂ (π := fun _ => Bool) hsub ∘
        Set.domRestrict {j | ser (z j) = ser (w j)} := rfl
  have m1 : Measurable (Set.domRestrict {j | ser (z j) = ser (w j)} : R8.H8H.Bits.Seq → _) :=
    Measurable.of_eval fun k => measurable_pi_apply k.1
  have m2 : Measurable (Set.domRestrict₂ (π := fun _ => Bool) hsub) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  rw [hc, ← Measure.map_map m2 m1, ← Measure.map_map m2 m1]
  exact congrArg _ (h (fun j => ser (z j)) fun j => ser (w j))

/-- **The kernel of the registered game pulled back along the series keeps the agreement-set
condition.** -/
theorem series_noSignalling (κ : Kernel (ℕ+ → I) (ℕ+ → Bool))
    (h : R8.H8H.Interval.NoSignalling κ) : R8.H8H.Bits.NoSignalling (onSer (renumber κ)) :=
  onSer_noSignalling (renumber_multi h)

/-- Pulled back along the series or along `real`, a Markov kernel gives the same law of
(hats, outputs) in the game on bits. -/
theorem law_onSer (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] :
    R8.H8H.Bits.law (onSer κ) = R8.H8H.Bits.law (onBits κ) := by
  have : IsProbabilityMeasure R8.H8H.Bits.hats :=
    inferInstanceAs (IsProbabilityMeasure HatGame.coin)
  unfold R8.H8H.Bits.law
  refine Measure.compProd_congr ?_
  filter_upwards [ser_eq_real] with x hx
  have e : (fun j => ser (R8.H8H.Bits.told x j)) = fun j => real (R8.H8H.Bits.told x j) :=
    funext hx.2
  show κ (fun j => ser (R8.H8H.Bits.told x j)) = κ (fun j => real (R8.H8H.Bits.told x j))
  rw [e]

lemma ae_law_range (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] :
    ∀ᵐ p ∂R8.H8H.Bits.law (onBits κ), p.1 ∈ Set.range bits := by
  have ms : MeasurableSet ((Set.range bits) ×ˢ (Set.univ : Set R8.H8H.Bits.Seq)) :=
    measurableEmbedding_bits.measurableSet_range.prod MeasurableSet.univ
  have h : ∀ᵐ p ∂R8.H8H.Bits.law (onBits κ),
      p ∈ (Set.range bits) ×ˢ (Set.univ : Set R8.H8H.Bits.Seq) := by
    rw [← law_map]
    exact (ae_map_iff (p := fun p => p ∈ (Set.range bits) ×ˢ (Set.univ : Set R8.H8H.Bits.Seq))
      measurable_toBits.aemeasurable ms).2 (ae_of_all _ fun p => ⟨Set.mem_range_self p.1, trivial⟩)
  filter_upwards [h] with p hp using hp.1

/-- **Forward correspondence along the binary series, for the registered game** (players
`1, 2, ...`; player `j` of the game on bits is player `j + 1` on [0,1]). `κ` any Markov kernel
from [0,1]^{1,2,...} to {0,1}^{1,2,...}; `onSer (renumber κ)` is `κ` read at the series of the
players' bit inputs. The law of (root, outputs) of the game on [0,1] is the image of the law of
(hats, outputs) of the game on bits under `(x, a) ↦ (ser x, a)`; and almost surely, for every
player, the input on [0,1] is the series of the input on bits and the two win events coincide. -/
theorem forward_series (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ] :
    (R8.H8H.Bits.law (onSer (renumber κ))).map
        (fun p => ((ser p.1, fun k : ℕ+ => p.2 k.natPred) : I × (ℕ+ → Bool))) = gameLaw κ ∧
    ∀ᵐ p ∂R8.H8H.Bits.law (onSer (renumber κ)), ∀ j : ℕ,
      ser (R8.H8H.Bits.told p.1 j) = received (ser p.1) j.succPNat ∧
        (R8.H8H.Bits.Win j p ↔ WinAt j (ser p.1, fun k : ℕ+ => p.2 k.natPred)) := by
  obtain ⟨h1, h2⟩ := forward_game κ
  rw [law_onSer]
  have good : ∀ᵐ p ∂R8.H8H.Bits.law (onBits (renumber κ)),
      ser p.1 = real p.1 ∧ ∀ j, ser (R8.H8H.Bits.told p.1 j) = real (R8.H8H.Bits.told p.1 j) := by
    filter_upwards [ae_law_range (renumber κ)] with p hp using ser_real_of_range hp
  constructor
  · rw [← h1]
    refine Measure.map_congr ?_
    filter_upwards [good] with p hp
    show ((ser p.1, fun k : ℕ+ => p.2 k.natPred) : I × (ℕ+ → Bool)) =
      (real p.1, fun k : ℕ+ => p.2 k.natPred)
    rw [hp.1]
  · filter_upwards [h2, good] with p hp hg j
    rw [hg.2 j, hg.1]
    exact hp j

/-- The three parts together, under the registered hypotheses. -/
theorem registered_series (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ]
    (h : R8.H8H.Interval.NoSignalling κ) :
    R8.H8H.Bits.NoSignalling (onSer (renumber κ)) ∧
    (R8.H8H.Bits.law (onSer (renumber κ))).map
        (fun p => ((ser p.1, fun k : ℕ+ => p.2 k.natPred) : I × (ℕ+ → Bool))) = gameLaw κ ∧
    ∀ᵐ p ∂R8.H8H.Bits.law (onSer (renumber κ)), ∀ j : ℕ,
      ser (R8.H8H.Bits.told p.1 j) = received (ser p.1) j.succPNat ∧
        (R8.H8H.Bits.Win j p ↔ WinAt j (ser p.1, fun k : ℕ+ => p.2 k.natPred)) :=
  ⟨series_noSignalling κ h, forward_series κ⟩

/-! ### Witnesses and instances -/

theorem integrable_S_bits_nonvacuous :
    ∃ (κ : Kernel (ℕ → R8.H8H.Bits.Seq) R8.H8H.Bits.Seq) (_ : ℕ),
      IsMarkovKernel κ ∧ R8.H8H.Bits.NoSignalling κ := by
  obtain ⟨κ, h1, h2⟩ := R8.H8H.Bits.registered_clauses_nonvacuous
  exact ⟨κ, 0, h1, h2⟩

theorem integrable_S_game_nonvacuous :
    ∃ (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) (_ : ℕ),
      IsMarkovKernel κ ∧ R8.H8H.Interval.NoSignalling κ :=
  ⟨ones', 0, inferInstance, ones'_ns⟩

/-- When every output is 1: the sum of the first ten signed indicators is integrable. -/
theorem integrable_S_game_instance : Integrable (R8.H8H.Core.S WinAt 10) (gameLaw ones') :=
  integrable_S_game ones' ones'_ns 10

theorem forward_series_nonvacuous : ∃ κ : Kernel (ℕ+ → I) (ℕ+ → Bool), IsMarkovKernel κ :=
  ⟨ones', inferInstance⟩

theorem series_noSignalling_nonvacuous :
    ∃ κ : Kernel (ℕ+ → I) (ℕ+ → Bool), R8.H8H.Interval.NoSignalling κ := ⟨ones', ones'_ns⟩

theorem registered_series_nonvacuous :
    ∃ κ : Kernel (ℕ+ → I) (ℕ+ → Bool), IsMarkovKernel κ ∧ R8.H8H.Interval.NoSignalling κ :=
  ⟨ones', inferInstance, ones'_ns⟩

theorem law_onSer_nonvacuous : ∃ κ : Kernel (ℕ → I) (ℕ → Bool), IsMarkovKernel κ :=
  ⟨ones, inferInstance⟩

/-- When every output is 1: the law of the registered game is the image of the law of the game on
bits under the series. -/
theorem forward_series_instance :
    (R8.H8H.Bits.law (onSer (renumber ones'))).map
        (fun p => ((ser p.1, fun k : ℕ+ => p.2 k.natPred) : I × (ℕ+ → Bool))) = gameLaw ones' :=
  (forward_series ones').1

theorem series_noSignalling_instance : R8.H8H.Bits.NoSignalling (onSer (renumber ones')) :=
  series_noSignalling ones' ones'_ns

theorem registered_series_instance : R8.H8H.Bits.NoSignalling (onSer (renumber ones')) :=
  (registered_series ones' ones'_ns).1

theorem law_onSer_instance : R8.H8H.Bits.law (onSer ones) = R8.H8H.Bits.law (onBits ones) :=
  law_onSer ones

/-- The series of the digits of the point 1 is 1. -/
theorem ser_bits_instance : ser (bits (1 : I)) = 1 := ser_bits 1

/-- The series of the constant sequence `true` has a sum, and it is `ser` of that sequence. -/
theorem ser_hasSum_instance :
    HasSum (fun j : ℕ => (if (true : Bool) = true then (1 : ℝ) else 0) / 2 ^ (j + 1))
      ((ser fun _ => true : I) : ℝ) :=
  ser_hasSum fun _ => true

end R8.COORD.Series

#print axioms R8.COORD.Series.integrable_S_bits
#print axioms R8.COORD.Series.integrable_S_game
#print axioms R8.COORD.Series.ser_hasSum
#print axioms R8.COORD.Series.measurable_ser
#print axioms R8.COORD.Series.ser_bits
#print axioms R8.COORD.Series.ser_eq_real
#print axioms R8.COORD.Series.series_noSignalling
#print axioms R8.COORD.Series.law_onSer
#print axioms R8.COORD.Series.forward_series
#print axioms R8.COORD.Series.registered_series
#print axioms R8.COORD.Series.integrable_S_bits_nonvacuous
#print axioms R8.COORD.Series.integrable_S_game_nonvacuous
#print axioms R8.COORD.Series.integrable_S_game_instance
#print axioms R8.COORD.Series.forward_series_nonvacuous
#print axioms R8.COORD.Series.series_noSignalling_nonvacuous
#print axioms R8.COORD.Series.registered_series_nonvacuous
#print axioms R8.COORD.Series.law_onSer_nonvacuous
#print axioms R8.COORD.Series.forward_series_instance
#print axioms R8.COORD.Series.series_noSignalling_instance
#print axioms R8.COORD.Series.registered_series_instance
#print axioms R8.COORD.Series.law_onSer_instance
#print axioms R8.COORD.Series.ser_bits_instance
#print axioms R8.COORD.Series.ser_hasSum_instance
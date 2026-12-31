import LongTable.P_myassm69_ocd37k
import LongTable.P_myao9b4z_2sa34m

/-!
# The registered clauses for the published game on [0,1]

First part, in the notions of `R8.H8E.UnitInterval` (post myao9b4z-2sa34m). That file defines the
game through the baker's map `baker`: `x_0` uniform on [0,1], `orbit x_0 n = baker^[n] x_0`, player
`j = 0, 1, ...` receives `told x_0 j = orbit x_0 (j+1)` and wins when `Correct x_0 a j`: its output,
read as 0 or 1, is `2 * orbit x_0 j - orbit x_0 (j+1)`. `MultiPartyNS` asks equal marginals on the
whole set of players whose inputs agree.

Second part, the game in the registered form (reference post myascftq-pqekqp), with every definition
written out here: the baker's map `B` on the real line, players `k = 1, 2, ...`.

The win indicator `R`, the sum `S = ∑ (2 R - 1)` and the filtration `G` of earlier wins are those of
`R8.H8H.Core` (post myassm69-ocd37k).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal unitInterval

namespace R8.H8H.Interval

open R8.H8H.Core R8.H8E.UnitInterval

/-! ## The game as posted in myao9b4z-2sa34m -/

/-- The law of (root, outputs): `x_0` uniform on [0,1], then outputs drawn from `κ` at `told x_0`. -/
noncomputable def law (κ : Kernel (ℕ → I) (ℕ → Bool)) : Measure (I × (ℕ → Bool)) :=
  (volume : Measure I) ⊗ₘ κ.comap told measurable_told

instance (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] : IsProbabilityMeasure (law κ) := by
  unfold law; infer_instance

/-- Player `j` wins: Eq. (1.5) holds for its output. -/
def Win (j : ℕ) (p : I × (ℕ → Bool)) : Prop := Correct p.1 p.2 j

lemma win_iff (j : ℕ) (p : I × (ℕ → Bool)) : Win j p ↔ p.2 j = bits p.1 j := correct_iff _ _ _

lemma measurableSet_win (j : ℕ) : MeasurableSet {p | Win j p} := by
  simp only [win_iff]
  exact measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd)
    ((measurable_pi_apply j).comp (measurable_bits.comp measurable_fst))

lemma measurable_reals : Measurable fun (y : ℕ → Bits.Seq) (j : ℕ) => real (y j) :=
  Measurable.of_eval fun j => measurable_real.comp (measurable_pi_apply j)

/-- The kernel on bits that reads each player's bits as a point of [0,1]. -/
noncomputable def onBits (κ : Kernel (ℕ → I) (ℕ → Bool)) : Kernel (ℕ → Bits.Seq) Bits.Seq :=
  κ.comap _ measurable_reals

instance (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] : IsMarkovKernel (onBits κ) := by
  unfold onBits; infer_instance

lemma onBits_noSignalling {κ : Kernel (ℕ → I) (ℕ → Bool)} (h : MultiPartyNS κ) :
    Bits.NoSignalling (onBits κ) := by
  intro z w
  have hsub : {j | z j = w j} ⊆ {j | real (z j) = real (w j)} := fun j hj => congrArg real hj
  have hc : (Set.domRestrict {j | z j = w j} : Bits.Seq → _) =
      Set.domRestrict₂ (π := fun _ => Bool) hsub ∘
        Set.domRestrict {j | real (z j) = real (w j)} := rfl
  have m1 : Measurable (Set.domRestrict {j | real (z j) = real (w j)} : Bits.Seq → _) :=
    Measurable.of_eval fun k => measurable_pi_apply k.1
  have m2 : Measurable (Set.domRestrict₂ (π := fun _ => Bool) hsub) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  rw [hc, ← Measure.map_map m2 m1, ← Measure.map_map m2 m1]
  exact congrArg _ (h (fun j => real (z j)) fun j => real (w j))

lemma measurable_toBits :
    Measurable fun p : I × (ℕ → Bool) => ((bits p.1, p.2) : Bits.Seq × Bits.Seq) :=
  (measurable_bits.comp measurable_fst).prodMk measurable_snd

/-- Read through the binary digits of the root, the law of the game on [0,1] is the law of the game
on bits. -/
theorem law_map (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] :
    (law κ).map (fun p => (bits p.1, p.2)) = Bits.law (onBits κ) := by
  ext A hA
  have hb : Bits.hats = (volume : Measure I).map bits := by
    have hf : Bits.fair = HatClaimB.coin := add_comm _ _
    rw [map_bits, HatClaimB.hatLaw, ← hf]; rfl
  have : SFinite Bits.hats := by rw [hb]; infer_instance
  rw [Measure.map_apply measurable_toBits hA, law, Bits.law,
    Measure.compProd_apply (measurable_toBits hA), Measure.compProd_apply hA, hb,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) measurable_bits]
  refine lintegral_congr fun x => ?_
  have e : ((onBits κ).comap Bits.told Bits.measurable_told) (bits x) =
      (κ.comap told measurable_told) x := by
    change κ (fun j => real (Bits.told (bits x) j)) = κ (told x)
    have : ∀ j, Bits.told (bits x) j = bits (told x j) := fun j => (congrFun (bits_told x) j).symm
    simp only [this, real_bits]
  rw [e]; rfl

/-- The pattern of wins is a fair pattern. -/
lemma fairPattern (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] (h : MultiPartyNS κ) :
    FairPattern (law κ) Win fun p => HatGame.winners (bits p.1, p.2) where
  meas := HatGame.measurable_winners.comp measurable_toBits
  law := by
    have := (Bits.fairPattern (onBits κ) (onBits_noSignalling h)).law
    rw [← law_map, Measure.map_map HatGame.measurable_winners measurable_toBits] at this
    exact this
  iff j p := by simp [HatGame.winners, win_iff]

/-- **The law of win patterns, on [0,1].** -/
theorem pattern_law (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] (h : MultiPartyNS κ)
    (F : Finset ℕ) (ε : ℕ → Bool) :
    law κ {p | ∀ j ∈ F, (Win j p ↔ ε j = true)} = 2⁻¹ ^ F.card :=
  (fairPattern κ h).pattern F ε

/-- The tail bound without the factor 2. -/
theorem tail_bound (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] (h : MultiPartyNS κ)
    (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    (law κ).real {p | u ≤ S Win n p} ≤ Real.exp (-u ^ 2 / (2 * n)) :=
  (fairPattern κ h).tail n hu

/-- **The four registered clauses for the game of myao9b4z-2sa34m.** -/
theorem registered_clauses (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ]
    (h : MultiPartyNS κ) :
    ((∀ j, law κ {p | R Win j p = 1} = 1 / 2) ∧
      ∀ n : ℕ, ∫ p, ∑ j ∈ Finset.range n, R Win j p ∂law κ = n / 2) ∧
    (Martingale (S Win) (G Win measurableSet_win) (law κ) ∧
      ∀ n p, |S Win (n + 1) p - S Win n p| = 1) ∧
    (∀ (n : ℕ) (u : ℝ), 1 ≤ n → 0 < u →
      (law κ).real {p | u ≤ S Win n p} ≤ 2 * Real.exp (-u ^ 2 / (2 * n))) ∧
    ∀ᵐ p ∂law κ,
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, R Win j p) / n) atTop (𝓝 (1 / 2)) :=
  have H := fairPattern κ h
  ⟨⟨H.prob, H.expected⟩, ⟨H.martingale _, abs_step Win⟩, fun n _ _ hu => H.tail_two n hu.le,
    H.share⟩

/-! ## The game in the registered form

`t` uniform on [0,1]; `B t = 2 t` for `t < 1/2` and `2 t - 1` otherwise; `t_k = B^k t`; player
`k ≥ 1` receives `t_k` and wins when `a_k = 2 t_(k-1) - t_k`. The players are `ℕ+ = {1, 2, ...}`. -/

/-- The baker's map as a function on the real line. -/
noncomputable def B (t : ℝ) : ℝ := if t < 1 / 2 then 2 * t else 2 * t - 1

/-- `t_k = B^k t` lies in [0,1] when `t` does. -/
lemma B_iterate_mem (t : I) (k : ℕ) : B^[k] (t : ℝ) ∈ I := by
  have hB : ∀ x ∈ I, B x ∈ I := by
    intro x hx
    unfold B
    split_ifs with h
    · exact ⟨by linarith [hx.1], by linarith⟩
    · exact ⟨by linarith, by linarith [hx.2]⟩
  induction k with
  | zero => exact t.2
  | succ k ih => rw [Function.iterate_succ_apply']; exact hB _ ih

/-- The joint input: player `k ≥ 1` receives `t_k`. -/
noncomputable def received (t : I) : ℕ+ → I := fun k => ⟨B^[k] (t : ℝ), B_iterate_mem t k⟩

/-- Player `k ≥ 1` wins: `a_k = 2 t_(k-1) - t_k`, the output being read as 0 or 1. -/
def Wins (k : ℕ+) (p : I × (ℕ+ → Bool)) : Prop :=
  (if p.2 k = true then (1 : ℝ) else 0) = 2 * B^[(k : ℕ) - 1] (p.1 : ℝ) - B^[(k : ℕ)] (p.1 : ℝ)

/-- No-signalling: equal marginals on the whole set of players whose inputs agree. -/
def NoSignalling (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) : Prop :=
  ∀ z w : ℕ+ → I,
    (κ z).map (Set.domRestrict {k | z k = w k}) = (κ w).map (Set.domRestrict {k | z k = w k})

/-- The measure `volume` on [0,1] is Lebesgue measure on the line restricted to `{t | 0 ≤ t ≤ 1}`. -/
theorem volume_uniform :
    (volume : Measure I).map (fun t : I => (t : ℝ)) =
      (volume : Measure ℝ).restrict {t | 0 ≤ t ∧ t ≤ 1} :=
  map_comap_subtype_coe measurableSet_Icc _

lemma baker_eq (x : I) : (baker x : ℝ) = B x := by
  unfold baker B
  split_ifs <;> rfl

lemma orbit_eq (t : I) (n : ℕ) : (orbit t n : ℝ) = B^[n] (t : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold orbit at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', baker_eq, ih]

/-- **The two games agree at every root `t`, with no exceptional set.** Player `j = 0, 1, ...` of
myao9b4z-2sa34m is player `j + 1` of the registered game: same input, same win event. -/
theorem games_agree (t : I) (a : ℕ+ → Bool) (j : ℕ) :
    told t j = received t j.succPNat ∧
      (Correct t (fun i => a i.succPNat) j ↔ Wins j.succPNat (t, a)) := by
  constructor
  · exact Subtype.ext (orbit_eq t (j + 1))
  · simp only [Correct, Wins, orbit_eq, Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.add_sub_cancel]

lemma received_eq (t : I) : received t = fun k : ℕ+ => told t k.natPred := by
  funext k
  rw [(games_agree t (fun _ => true) k.natPred).1, PNat.succPNat_natPred]

lemma measurable_received : Measurable received := by
  rw [funext received_eq]
  exact Measurable.of_eval fun k => (measurable_pi_apply k.natPred).comp measurable_told

/-- The law of (root, outputs) in the registered game: `t` uniform on [0,1], then outputs drawn from
`κ` at `(t_1, t_2, ...)`. -/
noncomputable def gameLaw (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) : Measure (I × (ℕ+ → Bool)) :=
  (volume : Measure I) ⊗ₘ κ.comap received measurable_received

instance (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ] :
    IsProbabilityMeasure (gameLaw κ) := by unfold gameLaw; infer_instance

/-- The win events in order: `WinAt j` says that player `j + 1` wins, `j = 0, 1, ...`; the first `n`
of them are those of the players `1, ..., n`. -/
def WinAt (j : ℕ) (p : I × (ℕ+ → Bool)) : Prop := Wins j.succPNat p

lemma measurable_shift : Measurable fun (a : ℕ+ → Bool) (j : ℕ) => a j.succPNat :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma measurable_unshift : Measurable fun (y : ℕ → I) (k : ℕ+) => y k.natPred :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Renumbering the outputs from 0. -/
def shift (p : I × (ℕ+ → Bool)) : I × (ℕ → Bool) := (p.1, fun j => p.2 j.succPNat)

lemma measurable_shift' : Measurable shift :=
  measurable_fst.prodMk (measurable_shift.comp measurable_snd)

/-- The kernel with players renumbered from 0. -/
noncomputable def renumber (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) : Kernel (ℕ → I) (ℕ → Bool) :=
  (κ.comap _ measurable_unshift).map fun a j => a j.succPNat

instance (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ] : IsMarkovKernel (renumber κ) := by
  unfold renumber; exact Kernel.IsMarkovKernel.map _ measurable_shift

lemma renumber_apply (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) (y : ℕ → I) :
    renumber κ y = (κ fun k => y k.natPred).map fun a j => a j.succPNat := by
  unfold renumber; rw [Kernel.map_apply _ measurable_shift]; rfl

lemma renumber_multi {κ : Kernel (ℕ+ → I) (ℕ+ → Bool)} (h : NoSignalling κ) :
    MultiPartyNS (renumber κ) := by
  intro y y'
  let T : Set ℕ := {j | y j = y' j}
  let T' : Set ℕ+ := {k | y k.natPred = y' k.natPred}
  have hm : Measurable (Set.domRestrict T : (ℕ → Bool) → _) :=
    Measurable.of_eval fun k => measurable_pi_apply k.1
  have hm' : Measurable (Set.domRestrict T' : (ℕ+ → Bool) → _) :=
    Measurable.of_eval fun k => measurable_pi_apply k.1
  let g : (T' → Bool) → T → Bool := fun b j =>
    b ⟨j.1.succPNat, by simpa [T'] using (show y j.1 = y' j.1 from j.2)⟩
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have hc : Set.domRestrict T ∘ (fun (a : ℕ+ → Bool) (j : ℕ) => a j.succPNat) =
      g ∘ Set.domRestrict T' := rfl
  change (renumber κ y).map (Set.domRestrict T) = (renumber κ y').map (Set.domRestrict T)
  rw [renumber_apply, renumber_apply, Measure.map_map hm measurable_shift,
    Measure.map_map hm measurable_shift, hc, ← Measure.map_map hg hm', ← Measure.map_map hg hm']
  exact congrArg _ (h _ _)

lemma gameLaw_map (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ] :
    (gameLaw κ).map shift = law (renumber κ) := by
  ext A hA
  rw [Measure.map_apply measurable_shift' hA, gameLaw, law,
    Measure.compProd_apply (measurable_shift' hA), Measure.compProd_apply hA]
  refine lintegral_congr fun t => ?_
  rw [Kernel.comap_apply, Kernel.comap_apply, renumber_apply, ← received_eq,
    Measure.map_apply measurable_shift (measurable_prodMk_left hA)]
  rfl

lemma winAt_iff (j : ℕ) (p : I × (ℕ+ → Bool)) : WinAt j p ↔ Win j (shift p) :=
  (games_agree p.1 p.2 j).2.symm

lemma measurableSet_winAt (j : ℕ) : MeasurableSet {p | WinAt j p} := by
  simp only [winAt_iff]
  exact measurable_shift' (measurableSet_win j)

lemma fairPattern_game (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ] (h : NoSignalling κ) :
    FairPattern (gameLaw κ) WinAt fun p => HatGame.winners (bits p.1, (shift p).2) := by
  have H := fairPattern (renumber κ) (renumber_multi h)
  refine ⟨H.meas.comp measurable_shift', ?_, fun j p => (H.iff j _).trans (winAt_iff j p).symm⟩
  have := H.law
  rw [← gameLaw_map, Measure.map_map H.meas measurable_shift'] at this
  exact this

/-- **The four registered clauses for the registered game on [0,1]**, with the baker's map `B` and
players `k = 1, 2, ...`. -/
theorem registered_game (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ]
    (h : NoSignalling κ) :
    ((∀ j, gameLaw κ {p | R WinAt j p = 1} = 1 / 2) ∧
      ∀ n : ℕ, ∫ p, ∑ j ∈ Finset.range n, R WinAt j p ∂gameLaw κ = n / 2) ∧
    (Martingale (S WinAt) (G WinAt measurableSet_winAt) (gameLaw κ) ∧
      ∀ n p, |S WinAt (n + 1) p - S WinAt n p| = 1) ∧
    (∀ (n : ℕ) (u : ℝ), 1 ≤ n → 0 < u →
      (gameLaw κ).real {p | u ≤ S WinAt n p} ≤ 2 * Real.exp (-u ^ 2 / (2 * n))) ∧
    ∀ᵐ p ∂gameLaw κ,
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, R WinAt j p) / n) atTop (𝓝 (1 / 2)) :=
  have H := fairPattern_game κ h
  ⟨⟨H.prob, H.expected⟩, ⟨H.martingale _, abs_step WinAt⟩, fun n _ _ hu => H.tail_two n hu.le,
    H.share⟩

/-- The law of win patterns for the registered game; `WinAt j` is player `j + 1`. -/
theorem pattern_game (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) [IsMarkovKernel κ] (h : NoSignalling κ)
    (F : Finset ℕ) (ε : ℕ → Bool) :
    gameLaw κ {p | ∀ j ∈ F, (WinAt j p ↔ ε j = true)} = 2⁻¹ ^ F.card :=
  (fairPattern_game κ h).pattern F ε

/-! ## Witnesses: every player always outputs 1 -/

/-- Players numbered from 0, every output 1. -/
noncomputable def ones : Kernel (ℕ → I) (ℕ → Bool) := Kernel.const _ (Measure.dirac fun _ => true)

/-- Players numbered from 1, every output 1. -/
noncomputable def ones' : Kernel (ℕ+ → I) (ℕ+ → Bool) := Kernel.const _ (Measure.dirac fun _ => true)

instance : IsMarkovKernel ones := by unfold ones; infer_instance
instance : IsMarkovKernel ones' := by unfold ones'; infer_instance

lemma ones_multi : MultiPartyNS ones := fun y y' => by simp only [ones, Kernel.const_apply]
lemma ones'_ns : NoSignalling ones' := fun y y' => by simp only [ones', Kernel.const_apply]

theorem registered_clauses_nonvacuous :
    ∃ κ : Kernel (ℕ → I) (ℕ → Bool), IsMarkovKernel κ ∧ MultiPartyNS κ :=
  ⟨ones, inferInstance, ones_multi⟩

theorem pattern_law_nonvacuous : ∃ (κ : Kernel (ℕ → I) (ℕ → Bool)) (_ : Finset ℕ) (_ : ℕ → Bool),
    IsMarkovKernel κ ∧ MultiPartyNS κ :=
  ⟨ones, ∅, fun _ => true, inferInstance, ones_multi⟩

theorem tail_bound_nonvacuous : ∃ (κ : Kernel (ℕ → I) (ℕ → Bool)) (_ : ℕ) (u : ℝ),
    IsMarkovKernel κ ∧ MultiPartyNS κ ∧ 0 ≤ u :=
  ⟨ones, 0, 0, inferInstance, ones_multi, le_rfl⟩

theorem registered_game_nonvacuous :
    ∃ κ : Kernel (ℕ+ → I) (ℕ+ → Bool), IsMarkovKernel κ ∧ NoSignalling κ :=
  ⟨ones', inferInstance, ones'_ns⟩

theorem pattern_game_nonvacuous : ∃ (κ : Kernel (ℕ+ → I) (ℕ+ → Bool)) (_ : Finset ℕ)
    (_ : ℕ → Bool), IsMarkovKernel κ ∧ NoSignalling κ :=
  ⟨ones', ∅, fun _ => true, inferInstance, ones'_ns⟩

/-- When every output is 1, the expected number of winners among the first ten players is 5. -/
theorem registered_clauses_instance :
    ∫ p, ∑ j ∈ Finset.range 10, R Win j p ∂law ones = 5 :=
  ((registered_clauses ones ones_multi).1.2 10).trans (by norm_num)

/-- When every output is 1, players 0 and 1 both win with probability `1/4`. -/
theorem pattern_law_instance :
    law ones {p | ∀ j ∈ ({0, 1} : Finset ℕ), (Win j p ↔ true = true)} = 2⁻¹ ^ 2 :=
  pattern_law ones ones_multi {0, 1} fun _ => true

/-- When every output is 1, P(S_2 >= 2) is at most `exp (-1)` (its value is `1/4`). -/
theorem tail_bound_instance : (law ones).real {p | 2 ≤ S Win 2 p} ≤ Real.exp (-1) := by
  have := tail_bound ones ones_multi 2 2 (by norm_num)
  norm_num at this ⊢
  exact this

/-- The same count in the registered game, for the players `1, ..., 10`. -/
theorem registered_game_instance :
    ∫ p, ∑ j ∈ Finset.range 10, R WinAt j p ∂gameLaw ones' = 5 :=
  ((registered_game ones' ones'_ns).1.2 10).trans (by norm_num)

/-- In the registered game with every output 1, players 1 and 2 both win with probability `1/4`. -/
theorem pattern_game_instance :
    gameLaw ones' {p | ∀ j ∈ ({0, 1} : Finset ℕ), (WinAt j p ↔ true = true)} = 2⁻¹ ^ 2 :=
  pattern_game ones' ones'_ns {0, 1} fun _ => true

end R8.H8H.Interval

#print axioms R8.H8H.Interval.registered_clauses
#print axioms R8.H8H.Interval.pattern_law
#print axioms R8.H8H.Interval.tail_bound
#print axioms R8.H8H.Interval.registered_game
#print axioms R8.H8H.Interval.pattern_game
#print axioms R8.H8H.Interval.games_agree
#print axioms R8.H8H.Interval.volume_uniform
#print axioms R8.H8H.Interval.law_map
#print axioms R8.H8H.Interval.registered_clauses_nonvacuous
#print axioms R8.H8H.Interval.pattern_law_nonvacuous
#print axioms R8.H8H.Interval.tail_bound_nonvacuous
#print axioms R8.H8H.Interval.registered_game_nonvacuous
#print axioms R8.H8H.Interval.pattern_game_nonvacuous
#print axioms R8.H8H.Interval.registered_clauses_instance
#print axioms R8.H8H.Interval.pattern_law_instance
#print axioms R8.H8H.Interval.tail_bound_instance
#print axioms R8.H8H.Interval.registered_game_instance
#print axioms R8.H8H.Interval.pattern_game_instance
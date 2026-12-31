import LongTable.P_myb2m1wr_c2nbng
import LongTable.P_myape82b_vraaqm

/-!
# The approximation cannot be uniform over the reports

Post myb2m1wr-c2nbng: for a FIXED law of the reports, finitely many players of the full-sight box are
within any `ε > 0` of a jointly measurable local strategy with shared randomness. Here: with
infinitely many hats and two players `a ≠ b`, no such strategy is within `ε < 1/2` of the box for
ALL reports. The definitions `coins` and `answer` are those of myb2m1wr-c2nbng: `answer y c j` is the
box's answer of player `j` on the reports `y` for the fair coins `c`. `flip1 k u` (post
my97tcuq-zapemp) is `u` with entry `k` changed.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Topology symmDiff
open R3.H3 R8.H8G R11.H11A.Approx

namespace R11.H11A.Uniform

variable {V : Type*}

/-- Changing one far hat hardly changes a measurable event about fair hats. -/
lemma flip_small {W : Set (V → Bool)} (hW : MeasurableSet W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset V, ∀ k ∉ F, (hats V).real (W ∆ (flip1 k ⁻¹' W)) < δ := by
  obtain ⟨t, ht, hlt⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (hats V)
    isSetAlgebra_measurableCylinders generateFrom_measurableCylinders.symm).approx W hW
      (measure_ne_top _ _) (δ / 2) (by linarith)
  obtain ⟨F, T, mT, rfl⟩ := (mem_measurableCylinders t).1 ht
  have mt := MeasurableSet.of_mem_measurableCylinders ht
  have hd : (hats V).real (W ∆ cylinder F T) < δ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hlt
  refine ⟨F, fun k hk => ?_⟩
  have inv (x : V → Bool) : flip1 k x ∈ cylinder F T ↔ x ∈ cylinder F T := by
    have : F.restrict (flip1 k x) = F.restrict x := by
      funext i
      have : i.1 ≠ k := fun e => hk (e ▸ i.2)
      simp [flip1, this]
    simp only [mem_cylinder, this]
  have sub : W ∆ (flip1 k ⁻¹' W) ⊆ (W ∆ cylinder F T) ∪ flip1 k ⁻¹' (W ∆ cylinder F T) := by
    intro x hx
    have := inv x
    simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_preimage] at hx ⊢
    tauto
  have e : (hats V).real (flip1 k ⁻¹' (W ∆ cylinder F T)) = (hats V).real (W ∆ cylinder F T) := by
    rw [← map_measureReal_apply (measurable_flip1 k) (hW.symmDiff mt), hats_map_flip1]
  have := (measureReal_mono (μ := hats V) sub).trans (measureReal_union_le _ _)
  linarith

section

variable {Λ : Type*} [MeasurableSpace Λ] (ρ : Measure Λ) [IsProbabilityMeasure ρ]

/-- The same with shared randomness, on average: along infinitely many hats the probability that the
answer changes tends to zero. -/
lemma flip_tendsto {h : Λ × (V → Bool) → Bool} (hh : Measurable h) {k : ℕ → V}
    (hk : Function.Injective k) :
    Tendsto (fun n => (ρ.prod (hats V)) {p | h (p.1, flip1 (k n) p.2) ≠ h p}) atTop (𝓝 0) := by
  have ms (n : ℕ) : MeasurableSet {p : Λ × (V → Bool) | h (p.1, flip1 (k n) p.2) ≠ h p} :=
    (measurableSet_eq_fun (hh.comp (measurable_fst.prodMk
      ((measurable_flip1 (k n)).comp measurable_snd))) hh).compl
  simp only [Measure.prod_apply (ms _)]
  have := tendsto_lintegral_of_dominated_convergence (μ := ρ) (f := fun _ => 0)
    (F := fun n l => (hats V) (Prod.mk l ⁻¹' {p | h (p.1, flip1 (k n) p.2) ≠ h p}))
    (fun _ => 1) (fun n => measurable_measure_prodMk_left (ms n))
    (fun n => ae_of_all _ fun l => prob_le_one) (by simp) (ae_of_all _ fun l => ?_)
  · simpa using this
  have hW : MeasurableSet {u | h (l, u) = true} :=
    (hh.comp measurable_prodMk_left) (measurableSet_singleton true)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases ht : δ = ∞
  · simp [ht]
  obtain ⟨F, hF⟩ := flip_small hW (ENNReal.toReal_pos hδ.ne' ht)
  have fin : {n | k n ∈ F}.Finite := F.finite_toSet.preimage hk.injOn
  have : ∀ᶠ n in atTop, k n ∉ F := by
    rw [← Nat.cofinite_eq_atTop]; exact fin.compl_mem_cofinite
  filter_upwards [this] with n hn
  have e : Prod.mk l ⁻¹' {p | h (p.1, flip1 (k n) p.2) ≠ h p} =
      {u | h (l, u) = true} ∆ (flip1 (k n) ⁻¹' {u | h (l, u) = true}) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_symmDiff]
    cases h (l, u) <;> cases h (l, flip1 (k n) u) <;> simp
  rw [e]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).1 (hF _ hn).le

/-- **No uniform approximation.** Infinitely many hats, two players `a ≠ b`, a probability space of
shared randomness, answers `g (l, u)` of `a` and `h (l, v)` of `b`, each jointly measurable in the
randomness and the own report, and `ε < 1/2`. For some reports `u` to `a` and `v` to `b` (everybody
except `b` is told `u`) and some event `T` about the two answers, the probabilities of `T` under the
box and under the strategy differ by more than `ε`. -/
theorem no_uniform_approximation [Countable V] [Infinite V] {a b : V} (hab : a ≠ b)
    {g h : Λ × (V → Bool) → Bool} (_hg : Measurable g) (hh : Measurable h) {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ (u v : V → Bool) (T : Set (Bool × Bool)),
      ε < |(coins V).real {c | (answer (fun j => if j = b then v else u) c a,
          answer (fun j => if j = b then v else u) c b) ∈ T} -
        ρ.real {l | (g (l, u), h (l, v)) ∈ T}| := by
  by_contra hc
  push Not at hc
  have own_a (u v : V → Bool) : Box.own (Classical.told b u v) a = Function.update u a false := by
    simp [Box.own, Classical.told, hab]
  have own_b (u v : V → Bool) : Box.own (Classical.told b u v) b = Function.update v b false := by
    simp [Box.own, Classical.told]
  -- near reports: the strategy has the right relation up to `ε`
  have rel (u v : V → Bool) (hn : Box.Near (Function.update u a false) (Function.update v b false)) :
      ρ.real {l | h (l, v) ≠ xor (g (l, u))
        (Box.odd (Function.update u a false) (Function.update v b false))} ≤ ε := by
    let o := Box.odd (Function.update u a false) (Function.update v b false)
    let T : Set (Bool × Bool) := {q | q.2 ≠ xor q.1 o}
    have h1 := Classical.pair_ae (Classical.told b u v) (a := a) (b := b)
      (by rw [own_a, own_b]; exact hn)
    rw [own_a, own_b, box_eq] at h1
    have ms : MeasurableSet {w : V → Bool | w b = xor (w a) o} :=
      measurableSet_eq_fun (measurable_pi_apply b) ((measurable_of_countable fun c : Bool =>
        xor c o).comp (measurable_pi_apply a))
    replace h1 := (ae_map_iff (mAnsR _).aemeasurable ms).1 h1
    have h0 : (coins V).real {c | (answer (fun j => if j = b then v else u) c a,
          answer (fun j => if j = b then v else u) c b) ∈ T} = 0 := by
      have h3 : coins V {c | (answer (fun j => if j = b then v else u) c a,
          answer (fun j => if j = b then v else u) c b) ∈ T} = 0 := ae_iff.1 h1
      rw [measureReal_def, h3, ENNReal.toReal_zero]
    have h2 := hc u v T
    rw [h0, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at h2
    exact h2
  have near0 (u : V → Bool) :
      Box.Near (Function.update u a false) (Function.update u b false) :=
    Box.near_iff.2 ⟨{a, b}, fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]⟩
  -- so changing a far hat changes the answer of `b`, up to `2ε`
  have far (k : V) (hk : k ≠ b) (u : V → Bool) :
      1 - 2 * ε ≤ ρ.real {l | h (l, flip1 k u) ≠ h (l, u)} := by
    have e : ∀ i ∉ ({k} : Finset V),
        Function.update u b false i = Function.update (flip1 k u) b false i := by
      intro i hi
      have hi : i ≠ k := by simpa using hi
      by_cases hib : i = b
      · subst hib; simp
      · simp [hib, flip1, hi]
    have n2 : Box.Near (Function.update u b false) (Function.update (flip1 k u) b false) :=
      Box.near_iff.2 ⟨{k}, e⟩
    have o2 : Box.odd (Function.update u b false) (Function.update (flip1 k u) b false) = true := by
      rw [Box.odd_eq_sum {k} e]; simp [flip1, hk]
    have r1 := rel u u (near0 u)
    have r2 := rel u (flip1 k u) ((near0 u).trans n2)
    rw [Box.odd_trans (near0 u) n2, o2] at r2
    have cover : (Set.univ : Set Λ) ⊆ {l | h (l, flip1 k u) ≠ h (l, u)} ∪
        ({l | h (l, u) ≠ xor (g (l, u))
          (Box.odd (Function.update u a false) (Function.update u b false))} ∪
        {l | h (l, flip1 k u) ≠ xor (g (l, u))
          (xor (Box.odd (Function.update u a false) (Function.update u b false)) true)}) := by
      intro l _
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      cases h (l, u) <;> cases h (l, flip1 k u) <;> cases g (l, u) <;>
        cases Box.odd (Function.update u a false) (Function.update u b false) <;> simp
    have t := (measureReal_mono (μ := ρ) cover).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
    rw [probReal_univ] at t
    linarith
  have inf : ({b}ᶜ : Set V).Infinite := (Set.finite_singleton b).infinite_compl
  let k : ℕ → V := fun n => inf.natEmbedding _ n
  have hk : Function.Injective k := Subtype.val_injective.comp (inf.natEmbedding _).injective
  have lower (n : ℕ) : ENNReal.ofReal (1 - 2 * ε) ≤
      (ρ.prod (hats V)) {p | h (p.1, flip1 (k n) p.2) ≠ h p} := by
    have ms : MeasurableSet {p : Λ × (V → Bool) | h (p.1, flip1 (k n) p.2) ≠ h p} :=
      (measurableSet_eq_fun (hh.comp (measurable_fst.prodMk
        ((measurable_flip1 (k n)).comp measurable_snd))) hh).compl
    rw [Measure.prod_apply_symm ms]
    calc ENNReal.ofReal (1 - 2 * ε) = ∫⁻ _, ENNReal.ofReal (1 - 2 * ε) ∂hats V := by simp
      _ ≤ _ := lintegral_mono fun u =>
        (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2
          (far (k n) (inf.natEmbedding _ n).2 u)
  have := ge_of_tendsto' (flip_tendsto ρ hh hk) lower
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith

end

/-! ## Reader's form: the definitions of `coins` and `answer` in full -/

/-- Independent fair coins, one for each element of `I`. -/
noncomputable def coins' (I : Type*) : Measure (I → Bool) := Measure.infinitePi fun _ =>
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- The report to player `j`, with the entry on their own hat replaced by `false`. -/
noncomputable def own' {V : Type*} (y : V → V → Bool) (j : V) : V → Bool :=
  fun i => if i = j then false else y j i

/-- The two colourings differ at finitely many places. -/
def Near' {V : Type*} (u v : V → Bool) : Prop := {k | u k ≠ v k}.Finite

/-- Is the number of places where the two colourings differ odd? (`false` if it is infinite.) -/
noncomputable def odd' {V : Type*} (u v : V → Bool) : Bool := decide (Odd {k | u k ≠ v k}.ncard)

/-- A fixed numbering of the players. -/
noncomputable def num' (V : Type*) [Countable V] : V → ℕ := (exists_injective_nat V).choose

/-- The first player, in this numbering, whose report is near that of `j`. -/
noncomputable def first' {V : Type*} [Countable V] (y : V → V → Bool) (j : V) : V :=
  Function.argminOn (num' V) {i | Near' (own' y i) (own' y j)} ⟨j, by simp [Near']⟩

/-- The answers of the box, given one fair coin for each player: the coin of the first near player,
reversed when the two reports differ at an odd number of places. -/
noncomputable def answer' {V : Type*} [Countable V] (y : V → V → Bool) (c : V → Bool) (j : V) :
    Bool := xor (c (first' y j)) (odd' (own' y (first' y j)) (own' y j))

/-- `no_uniform_approximation` with these definitions; they agree with the imported ones by `rfl`. -/
theorem no_uniform_approximation_reader {V Λ : Type*} [MeasurableSpace Λ] (ρ : Measure Λ)
    [IsProbabilityMeasure ρ] [Countable V] [Infinite V] {a b : V} (hab : a ≠ b)
    {g h : Λ × (V → Bool) → Bool} (hg : Measurable g) (hh : Measurable h) {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ (u v : V → Bool) (T : Set (Bool × Bool)),
      ε < |(coins' V).real {c | (answer' (fun j => if j = b then v else u) c a,
          answer' (fun j => if j = b then v else u) c b) ∈ T} -
        ρ.real {l | (g (l, u), h (l, v)) ∈ T}| :=
  no_uniform_approximation ρ hab hg hh hε

/-! ## Witnesses -/

theorem no_uniform_approximation_nonvacuous :
    ∃ (V Λ : Type) (_ : MeasurableSpace Λ) (ρ : Measure Λ) (a b : V)
      (g h : Λ × (V → Bool) → Bool) (ε : ℝ), IsProbabilityMeasure ρ ∧ Countable V ∧ Infinite V ∧
      a ≠ b ∧ Measurable g ∧ Measurable h ∧ ε < 1 / 2 :=
  ⟨ℕ, Unit, inferInstance, Measure.dirac (), 0, 1, fun _ => false, fun _ => false, 0,
    inferInstance, inferInstance, inferInstance, by decide, measurable_const, measurable_const,
    by norm_num⟩

/-- **A case.** Hats `0, 1, 2, ...`; players `0` and `1` answer with one shared fair coin whatever
they are told. For some reports this is further than `1/4` from the box. -/
theorem no_uniform_approximation_instance :
    ∃ (u v : ℕ → Bool) (T : Set (Bool × Bool)),
      1 / 4 < |(coins ℕ).real {c | (answer (fun j => if j = 1 then v else u) c 0,
          answer (fun j => if j = 1 then v else u) c 1) ∈ T} -
        (coins (Fin 1)).real {l | (l 0, l 0) ∈ T}| := by
  have m : Measurable fun p : (Fin 1 → Bool) × (ℕ → Bool) => p.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have hq : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨u, v, T, h⟩ := no_uniform_approximation (V := ℕ) (coins (Fin 1)) zero_ne_one m m hq
  refine ⟨u, v, T, ?_⟩
  convert h

end R11.H11A.Uniform

#print axioms R11.H11A.Uniform.no_uniform_approximation
#print axioms R11.H11A.Uniform.no_uniform_approximation_reader
#print axioms R11.H11A.Uniform.no_uniform_approximation_nonvacuous
#print axioms R11.H11A.Uniform.no_uniform_approximation_instance
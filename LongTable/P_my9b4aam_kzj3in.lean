import LongTable.P_my9b0xh9_dfcaeb
import LongTable.P_my97pxez_bu6pa2

/-!
Measurability of the two-player marginals is strictly weaker than measurability of the model.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R4.H4L.PairWeak

open R3.H3

/-! ## The pair hypothesis is strictly weaker -/

/-- Flips of single hats generate all changes on a finite set, so a probability on `F → Bool` that
is invariant under every coordinate flip is determined. -/
lemma eq_of_flip_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] (μ ν : Measure (ι → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i c, μ {Function.update c i (!c i)} = μ {c})
    (hν : ∀ i c, ν {Function.update c i (!c i)} = ν {c}) : μ = ν := by
  have const (ρ : Measure (ι → Bool)) [IsProbabilityMeasure ρ]
      (h : ∀ i c, ρ {Function.update c i (!c i)} = ρ {c}) (c : ι → Bool) :
      ρ {c} = (Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹ := by
    have all (d : ι → Bool) : ρ {d} = ρ {c} := by
      have step (D : Finset ι) : ρ {fun i => if i ∈ D then d i else c i} = ρ {c} := by
        induction D using Finset.induction_on with
        | empty => simp
        | insert a D ha ih =>
          have e : (fun i => if i ∈ insert a D then d i else c i) =
              Function.update (fun i => if i ∈ D then d i else c i) a (d a) := by
            funext i
            by_cases hi : i = a
            · subst hi; simp
            · simp [hi]
          rw [e, ← ih]
          by_cases hd : d a = c a
          · rw [hd, Function.update_eq_self_iff.2 (by simp [ha])]
          · have : d a = !(if a ∈ D then d a else c a) := by
              rw [ite_eq_right ha]; revert hd; cases d a <;> cases c a <;> simp
            rw [this]; exact h a _
      simpa using step Finset.univ
    have total : ∑ d : ι → Bool, ρ {d} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    simp_rw [all] at total
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at total
    exact ENNReal.eq_inv_of_mul_eq_one_left total
  refine Measure.ext_of_singleton fun c => ?_
  rw [const μ hμ, const ν hν]

/-- Fair hats with hat `2` replaced by the parity of hats `0` and `1`. -/
def tie (r : ℕ → Bool) : ℕ → Bool := Function.update r 2 (xor (r 0) (r 1))

lemma measurable_tie : Measurable tie := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i = 2
  · have : (fun r => tie r i) = fun r => xor (r 0) (r 1) := by funext r; simp [tie, h]
    rw [this]
    exact (measurable_of_countable fun q : Bool × Bool => xor q.1 q.2).comp
      (show Measurable fun r : ℕ → Bool => (r 0, r 1) by fun_prop)
  · have : (fun r => tie r i) = fun r => r i := by funext r; simp [tie, h]
    rw [this]; exact measurable_pi_apply i

/-- All two-player marginals of `tie` are those of independent fair bits. -/
lemma tie_pair (F : Finset ℕ) (hF : F.card ≤ 2) :
    ((hats ℕ).map tie).map F.restrict = (hats ℕ).map F.restrict := by
  have mr := measurable_restr F
  have mt := measurable_tie
  by_cases h2 : 2 ∈ F
  swap
  · rw [Measure.map_map mr mt]
    congr 1
    funext r ⟨i, hi⟩
    have : i ≠ 2 := fun e => h2 (e ▸ hi)
    simp [tie, this]
  have two (a b : ℕ) (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (a2 : a ≠ 2) (b2 : b ≠ 2) :
      False := by
    have : ({a, b, 2} : Finset ℕ) ⊆ F := by
      simp [Finset.insert_subset_iff, ha, hb, h2]
    have c := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨a, b, 2, hab, a2, b2, rfl⟩] at c
    omega
  -- invariance of both marginals under each coordinate flip
  have inv (f : (ℕ → Bool) → ℕ → Bool) (mf : Measurable f) (m : F)
      (S : (ℕ → Bool) → ℕ → Bool) (mS : Measurable S) (pS : (hats ℕ).map S = hats ℕ)
      (hS : ∀ r (i : F), f (S r) i = if (i : ℕ) = m then !f r i else f r i) (c : F → Bool) :
      (hats ℕ).map (F.restrict ∘ f) {Function.update c m (!c m)} =
        (hats ℕ).map (F.restrict ∘ f) {c} := by
    have mrf := mr.comp mf
    rw [Measure.map_apply mrf (measurableSet_singleton _),
      Measure.map_apply mrf (measurableSet_singleton _)]
    conv_lhs => rw [← pS]
    rw [Measure.map_apply mS (mrf (measurableSet_singleton _))]
    congr 1
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Function.comp_apply,
      Finset.restrict]
    refine forall_congr' fun i => ?_
    rw [hS]
    by_cases hi : i = m
    · subst hi; simp
    · have : (i : ℕ) ≠ m := fun e => hi (Subtype.ext e)
      simp [this, hi]
  have flips (a b : ℕ) (hab : a ≠ b) : (hats ℕ).map (flip1 a ∘ flip1 b) = hats ℕ := by
    rw [← Measure.map_map (measurable_flip1 a) (measurable_flip1 b), hats_map_flip1,
      hats_map_flip1]
  rw [Measure.map_map mr mt]
  refine eq_of_flip_invariant _ _ (fun m c => ?_) fun m c => ?_
  swap
  · refine inv id measurable_id m (flip1 m) (measurable_flip1 _) (hats_map_flip1 _)
      (fun r i => ?_) c
    by_cases hi : (i : ℕ) = m <;> simp [flip1, hi]
  by_cases hm : (m : ℕ) = 2
  · -- flip whichever of hats 0, 1 is outside `F`
    obtain ⟨k, hk, kF⟩ : ∃ k, (k = 0 ∨ k = 1) ∧ k ∉ F := by
      by_cases h0 : 0 ∈ F
      · exact ⟨1, Or.inr rfl, fun h1 => two 0 1 h0 h1 (by omega) (by omega) (by omega)⟩
      · exact ⟨0, Or.inl rfl, h0⟩
    refine inv tie mt m (flip1 k) (measurable_flip1 _) (hats_map_flip1 _) (fun r i => ?_) c
    have ik : (i : ℕ) ≠ k := fun e => kF (e ▸ i.2)
    by_cases hi : (i : ℕ) = 2
    · rcases hk with rfl | rfl <;> simp [tie, flip1, hi, hm]
    · simp [tie, flip1, hi, hm, ik]
  · by_cases h01 : (m : ℕ) = 0 ∨ (m : ℕ) = 1
    · refine inv tie mt m (flip1 0 ∘ flip1 1) ((measurable_flip1 _).comp (measurable_flip1 _))
        (flips 0 1 (by omega)) (fun r i => ?_) c
      by_cases hi : (i : ℕ) = 2
      · have : (2 : ℕ) ≠ m := Ne.symm hm
        simp [tie, flip1, hi, this]
      · have im : (i : ℕ) = m := by
          by_contra e
          exact two i m i.2 m.2 e hi hm
        rcases h01 with h | h <;> simp [tie, flip1, im, h]
    · refine inv tie mt m (flip1 m) (measurable_flip1 _) (hats_map_flip1 _) (fun r i => ?_) c
      obtain ⟨n0, n1⟩ := not_or.1 h01
      by_cases hi : (i : ℕ) = 2
      · simp [tie, flip1, hi, Ne.symm hm, Ne.symm n0, Ne.symm n1]
      · simp [tie, flip1, hi]

/-- **The hypothesis on pairs is strictly weaker than measurability of the model.** For every sight
relation on `ℕ` there is a model with `PairMeas` and `PairNoSig` that is not almost-everywhere
measurable. -/
theorem exists_pairMeas_not_aemeasurable (sees : ℕ → ℕ → Prop) :
    ∃ law : (ℕ → Bool) → Measure (ℕ → Bool), (∀ x, IsProbabilityMeasure (law x)) ∧
      PairMeas law ∧ PairNoSig sees law ∧ ¬ AEMeasurable law (hats ℕ) := by
  obtain ⟨g, -, hg⟩ := R3.H3L.AllNonMeas.all_players_nonmeasurable
  have coin_eq : HatGame.coin = hats ℕ := rfl
  obtain ⟨W, hW⟩ : ∃ W : Set (ℕ → Bool), ¬ NullMeasurableSet W (hats ℕ) :=
    ⟨_, coin_eq ▸ (hg 0).1⟩
  set τ := (hats ℕ).map tie with hτ
  have pτ : IsProbabilityMeasure τ := by rw [hτ]; infer_instance
  let law : (ℕ → Bool) → Measure (ℕ → Bool) := fun x => if x ∈ W then hats ℕ else τ
  have pair (x : ℕ → Bool) (F : Finset ℕ) (hF : F.card ≤ 2) :
      (law x).map F.restrict = (hats ℕ).map F.restrict := by
    by_cases h : x ∈ W
    · simp [law, h]
    · simp only [law, h, ite_false]; exact tie_pair F hF
  refine ⟨law, fun x => ?_, fun F hF => ?_, fun F hF i _ _ => ae_of_all _ fun x => ?_, fun hm => ?_⟩
  · by_cases h : x ∈ W <;> simp only [law, h, ite_true, ite_false] <;> infer_instance
  · simp_rw [pair _ F hF]; exact aemeasurable_const
  · rw [pair _ F hF, pair _ F hF]
  · let Z : Set (ℕ → Bool) := {a | a 2 = xor (a 0) (a 1)}
    have mZ : MeasurableSet Z := by
      have : Measurable fun a : ℕ → Bool => (a 2, a 0, a 1) := by fun_prop
      exact this (Set.toFinite {q : Bool × Bool × Bool | q.1 = xor q.2.1 q.2.2}).measurableSet
    have zτ : τ Z = 1 := by
      rw [hτ, Measure.map_apply measurable_tie mZ]
      have : tie ⁻¹' Z = Set.univ := by
        ext r; simp [Z, tie]
      rw [this, measure_univ]
    have zh : hats ℕ Z ≠ 1 := by
      intro h1
      have e : hats ℕ (flip1 2 ⁻¹' Z) = hats ℕ Z := by
        rw [← Measure.map_apply (measurable_flip1 2) mZ, hats_map_flip1]
      have c : flip1 2 ⁻¹' Z = Zᶜ := by
        ext a
        have hb : ∀ p q : Bool, ((!p) = q) ↔ ¬ p = q := by decide
        simp [Z, flip1, hb]
      rw [c, prob_compl_eq_one_sub mZ, h1, tsub_self] at e
      exact zero_ne_one e
    have me : AEMeasurable (fun x => law x Z) (hats ℕ) :=
      (Measure.measurable_coe mZ).comp_aemeasurable hm
    have : W = (fun x => law x Z) ⁻¹' {hats ℕ Z} := by
      ext x
      by_cases h : x ∈ W
      · simp [law, h]
      · simp [law, h, zτ, Ne.symm zh]
    exact hW (this ▸ me.nullMeasurable (measurableSet_singleton _))

end R4.H4L.PairWeak

#print axioms R4.H4L.PairWeak.exists_pairMeas_not_aemeasurable
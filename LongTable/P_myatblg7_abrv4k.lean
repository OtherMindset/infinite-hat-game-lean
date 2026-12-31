import LongTable.P_my9b4aam_kzj3in

/-! A stronger form of `R4.H4L.PairWeak.exists_pairMeas_not_aemeasurable` (post my9b4aam-kzj3in),
with nothing left to the reading of "pair no-signalling". In that post `PairNoSig sees law` says:
for every set `F` of at most two players and every `i` in `F` whose hat nobody in `F` sees, flipping
hat `i` leaves the marginal of `law x` on `F` unchanged for almost every `x`. The family built in its
proof has more: for every `x`, its marginal on every set of at most two players is the marginal of
independent fair coins. The proof below is that proof with this conclusion kept. Written and built by
the coordinator, after a remark of the other family's checker. -/

namespace R8.COORD.PairFair

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open R3.H3 R4.H4L.PairWeak

/-- Players `0, 1, 2, ...`. There is a family of probability laws of the joint guess, one for each
hat assignment `x`, such that for every `x` the guesses of any one or two players are independent
fair coins, while `x ↦ law x` is not almost-everywhere measurable for fair hats. -/
theorem exists_fair_pairs_not_aemeasurable :
    ∃ law : (ℕ → Bool) → Measure (ℕ → Bool), (∀ x, IsProbabilityMeasure (law x)) ∧
      (∀ F : Finset ℕ, F.card ≤ 2 → ∀ x, (law x).map F.restrict = (hats ℕ).map F.restrict) ∧
      ¬ AEMeasurable law (hats ℕ) := by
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
  refine ⟨law, fun x => ?_, fun F hF x => pair x F hF, fun hm => ?_⟩
  · by_cases h : x ∈ W <;> simp only [law, h, ite_true, ite_false] <;> infer_instance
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

/-- So the laws of the guesses of any one or two players do not depend on the hats at all: flipping
any hat, seen or not, changes none of them, at every `x`. The family as a whole is still not
almost-everywhere measurable. -/
theorem exists_pairs_constant_not_aemeasurable :
    ∃ law : (ℕ → Bool) → Measure (ℕ → Bool), (∀ x, IsProbabilityMeasure (law x)) ∧
      (∀ F : Finset ℕ, F.card ≤ 2 → ∀ x y, (law x).map F.restrict = (law y).map F.restrict) ∧
      ¬ AEMeasurable law (hats ℕ) := by
  obtain ⟨law, hp, h, hn⟩ := exists_fair_pairs_not_aemeasurable
  exact ⟨law, hp, fun F hF x y => (h F hF x).trans (h F hF y).symm, hn⟩

end R8.COORD.PairFair

#print axioms R8.COORD.PairFair.exists_fair_pairs_not_aemeasurable
#print axioms R8.COORD.PairFair.exists_pairs_constant_not_aemeasurable
import LongTable.P_my97tcuq_zapemp

/-!
# Independence of the wins holds exactly when the sight relation has no directed cycle

`V` is any set of players; `sees j i` says that player `j` sees hat `i`. Definitions are those of
the imported file.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R3.H3

variable {V : Type*}

/-! ## A cycle: a deterministic strategy whose results are tied together -/

/-- The kernel of a deterministic strategy. -/
noncomputable def det (f : (V → Bool) → V → Bool) (hf : Measurable f) : Kernel (V → Bool) (V → Bool) :=
  Kernel.deterministic f hf

instance (f : (V → Bool) → V → Bool) (hf : Measurable f) : IsMarkovKernel (det f hf) := by
  unfold det; infer_instance

theorem det_noSig {sees : V → V → Prop} {f : (V → Bool) → V → Bool} (hf : IsStrategy sees f) :
    NoSig sees (det f hf.meas) := by
  intro F x y hxy
  rw [det, Kernel.deterministic_apply, Kernel.deterministic_apply,
    Measure.map_dirac' (measurable_restr F), Measure.map_dirac' (measurable_restr F)]
  congr 1
  funext j
  exact hf.sight j x y (hxy j j.2)

lemma winLaw_det (f : (V → Bool) → V → Bool) (hf : Measurable f) {s : Set (V → Bool)}
    (hs : MeasurableSet s) : winLaw (det f hf) s = hats V {x | wins (x, f x) ∈ s} := by
  rw [winLaw, Measure.map_apply measurable_wins hs, play,
    Measure.compProd_apply (measurable_wins hs)]
  have m : MeasurableSet {x | wins (x, f x) ∈ s} :=
    (measurable_wins.comp (measurable_id.prodMk hf)) hs
  rw [← lintegral_indicator_one m]
  refine lintegral_congr fun x => ?_
  rw [det, Kernel.deterministic_apply' _ _ (measurable_prodMk_left (measurable_wins hs))]
  rfl

/-- The parity strategy for a set `F` in which hat `i` is seen by the member `p i`: each player
guesses the parity of the hats assigned to it. -/
noncomputable def parity (F : Finset V) (p : V → V) (x : V → Bool) : V → Bool :=
  fun j => decide (Odd ({i ∈ F | p i = j ∧ x i = true}.card))

lemma parity_isStrategy {sees : V → V → Prop} {F : Finset V} {p : V → V}
    (hp : ∀ i ∈ F, sees (p i) i) : IsStrategy sees (parity F p) := by
  refine ⟨Measurable.of_eval fun j => ?_, fun j x y h => ?_⟩
  · let g : (F → Bool) → Bool := fun c => decide (Odd
      ({i ∈ F | p i = j ∧ (if hi : i ∈ F then c ⟨i, hi⟩ else false) = true}.card))
    have : (fun x => parity F p x j) = g ∘ F.restrict := by
      funext x
      simp only [parity, g, Function.comp]
      congr 3
      refine Finset.filter_congr fun i hi => ?_
      simp [hi]
    rw [this]
    exact (measurable_of_countable g).comp (measurable_restr F)
  · unfold parity
    congr 3
    refine Finset.filter_congr fun i hi => ?_
    refine and_congr_right fun hij => ?_
    rw [h i (hij ▸ hp i hi)]

/-- With the parity strategy the number of losers in `F` is even, on every colouring. -/
theorem parity_even_losers {F : Finset V} {p : V → V} (hp : ∀ i ∈ F, p i ∈ F) (x : V → Bool) :
    Even ({j ∈ F | wins (x, parity F p x) j = false}.card) := by
  have z2 (n : ℕ) : ((if Odd n then 1 else 0 : ZMod 2)) = n := by
    split_ifs with h
    · exact ((ZMod.natCast_eq_one_iff_odd).2 h).symm
    · exact ((ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h)).symm
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_filter, Nat.cast_sum]
  have h1 : ∀ j ∈ F, (((if wins (x, parity F p x) j = false then 1 else 0 : ℕ)) : ZMod 2) =
      (∑ i ∈ F with p i = j, if x i = true then 1 else 0) + if x j = true then 1 else 0 := by
    intro j _
    have : (∑ i ∈ F with p i = j, if x i = true then (1 : ZMod 2) else 0) =
        if parity F p x j = true then 1 else 0 := by
      rw [Finset.sum_boole, Finset.filter_filter, ← z2]
      simp [parity]
    rw [this]
    cases h1 : parity F p x j <;> cases h2 : x j <;> simp [wins, h1, h2]
    decide
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_fiberwise_of_maps_to hp fun i => if x i = true then (1 : ZMod 2) else 0]
  exact CharTwo.add_self_eq_zero _

/-- If every member of `F` is seen by a member of `F`, a deterministic strategy never produces the
pattern "exactly one player of `F` loses". -/
theorem cycle_strategy {sees : V → V → Prop} {F : Finset V} (hne : F.Nonempty)
    (h : ∀ i ∈ F, ∃ j ∈ F, sees j i) : ∃ f, ∃ hf : IsStrategy sees f,
      (∀ x, Even ({j ∈ F | wins (x, f x) j = false}.card)) ∧ winLaw (det f hf.meas) ≠ hats V := by
  choose! p hpF hp using h
  refine ⟨parity F p, parity_isStrategy hp, parity_even_losers hpF, fun e => ?_⟩
  obtain ⟨i, hi⟩ := hne
  have h0 : winLaw (det (parity F p) (parity_isStrategy hp).meas)
      (pat F fun k => decide (k ≠ i)) = 0 := by
    rw [winLaw_det _ _ (measurableSet_pat _ _)]
    convert measure_empty (μ := hats V)
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    have h2 := parity_even_losers hpF x
    have : {j ∈ F | wins (x, parity F p x) j = false} = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hw⟩
        rw [hx j hj] at hw
        simpa using hw
      · rintro rfl
        exact ⟨hi, by rw [hx j hi]; simp⟩
    rw [this, Finset.card_singleton] at h2
    exact absurd h2 (by decide)
  rw [e, hats_pat] at h0
  simp at h0

/-- **Independence iff no cycle.** For any set of players and any sight relation, these agree:
no directed cycle; every measurable no-signalling model gives independent fair wins; every
measurable deterministic strategy does. -/
theorem independence_iff_acyclic (sees : V → V → Prop) : List.TFAE [
    Acyclic sees,
    ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → FlipNoSig sees κ → winLaw κ = hats V,
    ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ → winLaw κ = hats V,
    ∀ f, ∀ hf : IsStrategy sees f, winLaw (det f hf.meas) = hats V] := by
  tfae_have 1 → 2 := fun h κ _ hκ =>
    sightSym_eq_hats ((acyclic_iff_hasUnseen sees).1 h) _ (winLaw_sightSym κ hκ)
  tfae_have 2 → 3 := fun h κ hm hκ => h κ hm hκ.flip
  tfae_have 3 → 4 := fun h f hf => h _ inferInstance (det_noSig hf)
  tfae_have 4 → 1 := by
    intro h
    rw [acyclic_iff_hasUnseen]
    by_contra hc
    simp only [HasUnseen, Unseen, not_forall, not_exists, not_and, not_not] at hc
    obtain ⟨F, hF, hc⟩ := hc
    obtain ⟨f, hf, -, hne⟩ := cycle_strategy hF fun i hi => by simpa using hc i hi
    exact hne (h f hf)
  tfae_finish

theorem winLaw_of_acyclic {sees : V → V → Prop} (h : Acyclic sees)
    (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] (hκ : FlipNoSig sees κ) :
    winLaw κ = hats V :=
  sightSym_eq_hats ((acyclic_iff_hasUnseen sees).1 h) _ (winLaw_sightSym κ hκ)

/-- The chain of the 2025 game: player `j` sees the hats of all later players. -/
theorem chain_acyclic : Acyclic fun j k : ℕ => j < k := fun i h => by
  have : ∀ a b : ℕ, Relation.TransGen (fun j k : ℕ => j < k) a b → a < b := fun a b h => by
    induction h with
    | single h => exact h
    | tail _ h ih => exact ih.trans h
  exact (this i i h).false

/-- Two players who see each other already break independence. -/
theorem mutual_pair_not_acyclic {sees : V → V → Prop} {i j : V} (h : sees i j) (h' : sees j i) :
    ¬ Acyclic sees := fun hc => hc i ((Relation.TransGen.single h).tail h')

/-- The chain as a corollary: `HatGame.winners_law` for a model as in post my94vex1-x3mhp3. -/
theorem chain_winners_law (e : HatGame.Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling) :
    (e.game hM).map HatGame.winners = HatGame.coin := by
  refine winLaw_of_acyclic (sees := fun j k : ℕ => j < k) chain_acyclic (e.kernel hM) fun F i _ hi => ae_of_all _ fun x => ?_
  have hsub : ∀ k : F, i ≤ k.1 := fun k => not_lt.1 (hi k.1 k.2)
  let r : ({k | i ≤ k} → Bool) → F → Bool := fun c k => c ⟨k.1, hsub k⟩
  have mr : Measurable r := Measurable.of_eval fun k => measurable_pi_apply _
  have mt : Measurable (Set.domRestrict {k | i ≤ k} : (ℕ → Bool) → _) :=
    Measurable.of_eval fun k => measurable_pi_apply k.1
  have hr : (F.restrict : (ℕ → Bool) → _) = r ∘ Set.domRestrict {k | i ≤ k} := rfl
  rw [hr, ← Measure.map_map mr mt, ← Measure.map_map mr mt]
  congr 1
  refine hT i (flip1 i x) x fun k hk => ?_
  funext l
  have : k + 1 + l ≠ i := by omega
  simp [HatGame.tails, flip1, this]

/-- For players who do not see their own hats, the win indicators are independent for every
measurable no-signalling model iff there is no directed cycle. -/
theorem iIndepFun_iff_acyclic {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      iIndepFun (fun i (w : V → Bool) => w i) (winLaw κ)) ↔ Acyclic sees := by
  have ev (κ : Kernel (V → Bool) (V → Bool)) (hm : IsMarkovKernel κ) (hκ : NoSig sees κ) (i : V) :
      (winLaw κ).map (fun w => w i) = HatGame.fair := by
    refine Measure.ext_of_singleton fun b => ?_
    have h1 := pat_unseen (winLaw_sightSym κ hκ.flip) (F := {i}) (i := i) (by simp)
      (by simpa [Unseen] using hirr i) fun _ => b
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b)]
    have h2 : (fun w : V → Bool => w i) ⁻¹' {b} = pat {i} fun _ => b := by ext w; simp [pat]
    rw [h2, h1]
    have h3 : pat (({i} : Finset V).erase i) (fun _ => b) = Set.univ := by ext w; simp [pat]
    rw [h3, measure_univ]
    cases b <;> simp [HatGame.fair_apply]
  have hiff (κ : Kernel (V → Bool) (V → Bool)) (hm : IsMarkovKernel κ) (hκ : NoSig sees κ) :
      iIndepFun (fun i (w : V → Bool) => w i) (winLaw κ) ↔ winLaw κ = hats V := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    simp_rw [ev κ hm hκ]
    rw [show (fun (w : V → Bool) i => w i) = id from rfl, Measure.map_id]
    rfl
  have h13 : Acyclic sees ↔ ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      winLaw κ = hats V := (independence_iff_acyclic sees).out 1 3
  rw [h13]
  exact forall_congr' fun κ => forall₂_congr fun hm hκ => hiff κ hm hκ

end R3.H3

#print axioms R3.H3.independence_iff_acyclic
#print axioms R3.H3.cycle_strategy
#print axioms R3.H3.chain_winners_law
#print axioms R3.H3.iIndepFun_iff_acyclic
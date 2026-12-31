import LongTable.P_my984gzr_7yk627
import LongTable.P_my98jc7c_4pw8n2

/-!
# The one-half limit along every enumeration holds exactly when mutual cliques are bounded

Players are countably many and do not see their own hats. Two players are mutual when each sees the
other's hat. If mutual cliques are unbounded, one enumeration of all players and one measurable
deterministic strategy keep the share of winners away from `1/2` infinitely often, on every
colouring. The chain of the 2025 game is the case without mutual pairs.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R3.H3

variable {V : Type*}

/-! ## The converse: parity in every block -/

/-- In block `B k` each player guesses the parity of the other hats of its block; players outside
all blocks guess `false`. -/
noncomputable def blockParity (B : ℕ → Finset V) (x : V → Bool) : V → Bool := fun v =>
  if h : ∃ k, v ∈ B k then decide (Odd ({i ∈ B h.choose | i ≠ v ∧ x i = true}.card)) else false

lemma blockParity_of_mem {B : ℕ → Finset V} (hB : ∀ k l, k ≠ l → Disjoint (B k) (B l)) {k : ℕ} {v : V}
    (hv : v ∈ B k) (x : V → Bool) :
    blockParity B x v = decide (Odd ({i ∈ B k | i ≠ v ∧ x i = true}.card)) := by
  have h : ∃ k, v ∈ B k := ⟨k, hv⟩
  have e : h.choose = k := by
    by_contra hne
    exact Finset.disjoint_left.1 (hB _ _ hne) h.choose_spec hv
  rw [blockParity, dite_eq_left h, e]

lemma blockParity_isStrategy {sees : V → V → Prop} {B : ℕ → Finset V}
    (hc : ∀ k, MutualClique sees (B k)) : IsStrategy sees (blockParity B) := by
  refine ⟨Measurable.of_eval fun v => ?_, fun v x y h => ?_⟩
  · by_cases hv : ∃ k, v ∈ B k
    · let F := B hv.choose
      let g : (F → Bool) → Bool := fun c => decide (Odd
        ({i ∈ F | i ≠ v ∧ (if hi : i ∈ F then c ⟨i, hi⟩ else false) = true}.card))
      have : (fun x => blockParity B x v) = g ∘ F.restrict := by
        funext x
        simp only [blockParity, dite_eq_left hv, g, Function.comp]
        congr 3
        refine Finset.filter_congr fun i hi => ?_
        simp [F, hi]
      rw [this]
      exact (measurable_of_countable g).comp (measurable_restr F)
    · simp only [blockParity, dite_eq_right hv]
      exact measurable_const
  · by_cases hv : ∃ k, v ∈ B k
    · simp only [blockParity, dite_eq_left hv]
      congr 3
      refine Finset.filter_congr fun i hi => and_congr_right fun hne => ?_
      rw [h i (hc _ v hv.choose_spec i hi (Ne.symm hne)).1]
    · simp only [blockParity, dite_eq_right hv]

/-- In a block all players win together or lose together. -/
lemma blockParity_result {B : ℕ → Finset V} (hB : ∀ k l, k ≠ l → Disjoint (B k) (B l)) {k : ℕ} {v : V}
    (hv : v ∈ B k) (x : V → Bool) :
    blockParity B x v = x v ↔ Even ({i ∈ B k | x i = true}.card) := by
  rw [blockParity_of_mem hB hv]
  have e : ({i ∈ B k | x i = true}.card) =
      {i ∈ B k | i ≠ v ∧ x i = true}.card + if x v = true then 1 else 0 := by
    by_cases hx : x v = true
    · have : ({i ∈ B k | x i = true} : Finset V) = insert v {i ∈ B k | i ≠ v ∧ x i = true} := by
        ext i
        by_cases hi : i = v
        · subst hi; simp [hv, hx]
        · simp [hi]
      rw [this, Finset.card_insert_of_notMem (by simp), ite_eq_left hx]
    · rw [ite_eq_right hx, add_zero]
      congr 1
      refine Finset.filter_congr fun i _ => ⟨fun h => ⟨fun e => hx (e ▸ h), h⟩, fun h => h.2⟩
  rw [e]
  cases hx : x v <;> simp [Nat.even_add_one]

/-- **Unbounded mutual cliques.** There are an enumeration of all the players and a measurable
deterministic strategy using only seen hats such that, for every colouring, the share of winners
does not tend to `1/2`: infinitely often it is at most `1/4` or at least `3/4`. -/
theorem unbounded_cliques_strategy [Countable V] [Infinite V] {sees : V → V → Prop}
    (h : ∀ k : ℕ, ∃ C : Finset V, MutualClique sees C ∧ k < C.card) :
    ∃ (u : ℕ → V) (f : (V → Bool) → V → Bool), Function.Bijective u ∧ IsStrategy sees f ∧
      ∀ x, (∃ᶠ n : ℕ in atTop, (winCount u n (x, f x) : ℝ) / n ≤ 1 / 4 ∨
          3 / 4 ≤ (winCount u n (x, f x) : ℝ) / n) ∧
        ¬ Tendsto (fun n : ℕ => (winCount u n (x, f x) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  obtain ⟨u, B, n, hu, hn, hB, hc, hsub, hbig⟩ :=
    R3.H3L.Enum.exists_block_enumeration_image (fun i j => sees i j ∧ sees j i)
      fun N => by
        obtain ⟨C, hC, hcard⟩ := h N
        exact ⟨C, hcard.le, hC⟩
  refine ⟨u, blockParity B, hu, blockParity_isStrategy hc, fun x => ?_⟩
  have ext (k : ℕ) (hk : 0 < n k) : (winCount u (n k) (x, blockParity B x) : ℝ) / n k ≤ 1 / 4 ∨
      3 / 4 ≤ (winCount u (n k) (x, blockParity B x) : ℝ) / n k := by
    have hN : (0 : ℝ) < n k := by exact_mod_cast hk
    set A := (Finset.range (n k)).image u with hA
    have hAc : A.card = n k := by rw [hA, Finset.card_image_of_injective _ hu.1, Finset.card_range]
    have hw : winCount u (n k) (x, blockParity B x) = {v ∈ A | blockParity B x v = x v}.card := by
      rw [hA, Finset.filter_image, Finset.card_image_of_injective _ hu.1]
      simp [winCount]
    have hle : (B k).card ≤ n k := hAc ▸ Finset.card_le_card (hsub k)
    have hb := hbig k
    rw [div_le_iff₀ hN, le_div_iff₀ hN, hw]
    by_cases he : Even ({i ∈ B k | x i = true}.card)
    · right
      have h1 : (B k).card ≤ {v ∈ A | blockParity B x v = x v}.card :=
        Finset.card_le_card fun v hv => Finset.mem_filter.2
          ⟨hsub k hv, (blockParity_result hB hv x).2 he⟩
      have h2 : 3 * n k ≤ 4 * {v ∈ A | blockParity B x v = x v}.card := by omega
      have h3 : (3 : ℝ) * n k ≤ 4 * ({v ∈ A | blockParity B x v = x v}.card : ℝ) := by
        exact_mod_cast h2
      linarith
    · left
      have h1 : {v ∈ A | blockParity B x v = x v}.card ≤ (A \ B k).card :=
        Finset.card_le_card fun v hv => by
          rw [Finset.mem_filter] at hv
          exact Finset.mem_sdiff.2 ⟨hv.1, fun hv' => he ((blockParity_result hB hv' x).1 hv.2)⟩
      rw [Finset.card_sdiff_of_subset (hsub k), hAc] at h1
      have h2 : 4 * {v ∈ A | blockParity B x v = x v}.card ≤ n k := by omega
      have h3 : (4 : ℝ) * ({v ∈ A | blockParity B x v = x v}.card : ℝ) ≤ n k := by exact_mod_cast h2
      linarith
  have hfr : ∃ᶠ m : ℕ in atTop, (winCount u m (x, blockParity B x) : ℝ) / m ≤ 1 / 4 ∨
      3 / 4 ≤ (winCount u m (x, blockParity B x) : ℝ) / m := by
    rw [frequently_atTop]
    intro a
    exact ⟨n (a + 1), (Nat.le_succ a).trans hn.le_apply,
      ext _ (lt_of_lt_of_le (Nat.succ_pos a) hn.le_apply)⟩
  refine ⟨hfr, fun ht => ?_⟩
  have h1 := ht.eventually (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4))
  obtain ⟨m, hm, h2, h3⟩ := (hfr.and_eventually h1).exists
  rcases hm with hm | hm <;> linarith

/-- **The limit along every enumeration iff mutual cliques are bounded.** For countably many
players who do not see their own hats, these agree: the finite mutual cliques have bounded size;
every measurable no-signalling model has almost surely the limit share `1/2` along every sequence of
distinct players; the same along every enumeration of all players; every measurable deterministic
strategy has the limit `1/2` along every enumeration on at least one colouring. -/
theorem limit_iff_bounded_cliques [Countable V] [Infinite V] {sees : V → V → Prop}
    (hirr : ∀ i, ¬ sees i i) : List.TFAE [
    ∃ k : ℕ, ∀ C : Finset V, MutualClique sees C → C.card ≤ k,
    ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → FlipNoSig sees κ →
      ∀ u : ℕ → V, Function.Injective u →
        ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)),
    ∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      ∀ u : ℕ → V, Function.Bijective u →
        ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)),
    ∀ f, IsStrategy sees f → ∀ u : ℕ → V, Function.Bijective u →
        ∃ x, Tendsto (fun n : ℕ => (winCount u n (x, f x) : ℝ) / n) atTop (𝓝 (1 / 2))] := by
  tfae_have 1 → 2 := fun ⟨k, hk⟩ κ _ hκ u hu => share_tendsto_half hirr k hk κ hκ u hu
  tfae_have 2 → 3 := fun h κ hm hκ u hu => h κ hm hκ.flip u hu.1
  tfae_have 3 → 4 := by
    intro h f hf u hu
    have h1 := h (det f hf.meas) inferInstance (det_noSig hf) u hu
    rw [play, det, Measure.compProd_deterministic] at h1
    exact (ae_of_ae_map (measurable_id.prodMk hf.meas).aemeasurable h1).exists
  tfae_have 4 → 1 := by
    intro h
    by_contra hc
    push Not at hc
    obtain ⟨u, f, hu, hf, hx⟩ := unbounded_cliques_strategy hc
    obtain ⟨x, h1⟩ := h f hf u hu
    exact (hx x).2 h1
  tfae_finish

/-! ## The chain of the 2025 game -/

lemma chain_flipNoSig (e : HatGame.Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling) :
    FlipNoSig (fun j k : ℕ => j < k) (e.kernel hM) := by
  intro F i _ hi
  refine ae_of_all _ fun x => ?_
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

/-- In the chain no two players see each other, so mutual cliques have at most one member. -/
lemma chain_cliques (C : Finset ℕ) (h : MutualClique (fun j k : ℕ => j < k) C) : C.card ≤ 1 :=
  Finset.card_le_one.2 fun i hi j hj => by
    by_contra hne
    have := h i hi j hj hne
    omega

/-- `HatGame.comment_conjecture` (post my94vex1-x3mhp3), word for word, from the general theorems:
independence from the absence of cycles, the limit from the clique bound `1`. -/
theorem chain_comment_conjecture (e : HatGame.Model) (hNS : e.NoSignalling)
    (hmeas : Measurable e.law) :
    let P := e.game (HatGame.Model.measurableAlong_of_measurable hmeas)
    iIndepFun (fun j p => HatGame.winners p j) P ∧
    (∀ j, P {p | p.2 j = p.1 j} = 1 / 2) ∧
    ∀ᵐ p ∂P, Tendsto (fun n : ℕ => (HatGame.numWinners n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  intro P
  have hM := HatGame.Model.measurableAlong_of_measurable hmeas
  have hF := chain_flipNoSig e hM hNS.tail
  have law : P.map HatGame.winners = hats ℕ := winLaw_of_acyclic chain_acyclic (e.kernel hM) hF
  have hm (j : ℕ) : Measurable fun p => HatGame.winners p j :=
    (measurable_pi_apply j).comp HatGame.measurable_winners
  have h1 (j : ℕ) : P.map (fun p => HatGame.winners p j) = HatGame.fair := by
    have : (fun p => HatGame.winners p j) = (fun x : ℕ → Bool => x j) ∘ HatGame.winners := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply j) HatGame.measurable_winners, law]
    exact Measure.infinitePi_map_eval (fun _ => HatGame.fair) j
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    simp_rw [h1]
    exact law
  · have h2 : {p : (ℕ → Bool) × (ℕ → Bool) | p.2 j = p.1 j} =
        (fun p => HatGame.winners p j) ⁻¹' {true} := by ext p; simp [HatGame.winners]
    rw [h2, ← Measure.map_apply (hm j) (measurableSet_singleton _), h1]
    simp [HatGame.fair_apply]
  · have := share_tendsto_half (fun i => lt_irrefl i) 1 chain_cliques (e.kernel hM) hF id
      Function.injective_id
    filter_upwards [this] with p hp
    refine hp.congr fun n => ?_
    simp [winCount, HatGame.numWinners]

/-- Everybody sees everybody else: the clique bound fails, so the limit fails for some strategy and
enumeration. -/
theorem full_sight_fails : ∃ (u : ℕ → ℕ) (f : (ℕ → Bool) → ℕ → Bool), Function.Bijective u ∧
    IsStrategy (fun i j : ℕ => i ≠ j) f ∧
    ∀ x, ¬ Tendsto (fun n : ℕ => (winCount u n (x, f x) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  obtain ⟨u, f, hu, hf, h⟩ := unbounded_cliques_strategy (sees := fun i j : ℕ => i ≠ j)
    fun k => ⟨Finset.range (k + 1), fun i _ j _ hij => ⟨hij, hij.symm⟩, by simp⟩
  exact ⟨u, f, hu, hf, fun x => (h x).2⟩

end R3.H3

#print axioms R3.H3.limit_iff_bounded_cliques
#print axioms R3.H3.unbounded_cliques_strategy
#print axioms R3.H3.chain_comment_conjecture
#print axioms R3.H3.full_sight_fails
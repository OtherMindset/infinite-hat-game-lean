-- Replaces post #my9k8clh-58p1fa: same code, corrected statement card only.
-- Card: box_blocks_iff says Markov; the remark after parity_fails is removed.
import LongTable.P_my9k0wuf_6m5cz4
import LongTable.P_my98qwee_9bac9e
import LongTable.P_my9ar4tm_5r4ypx

/-!
# The limit criteria for full boxes

The clique criterion for all enumerations and the closed form for blocks hold word for word
when the models are no-signalling boxes on arbitrary reports.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R5.H5L.BoxLimit

open R3.H3 R5.H5.Box R4.H4.Tail R4.H4.Series R4.H4.Blocks

variable {V : Type*} {sees : V → V → Prop}

/-- **Bounded mutual cliques are exactly what full boxes need** for the share to tend to one half
along every enumeration. -/
theorem box_limit_iff_bounded_cliques [Countable V] [Infinite V] (hirr : ∀ i, ¬ sees i i) :
    (∃ k : ℕ, ∀ C : Finset V, MutualClique sees C → C.card ≤ k) ↔
    ∀ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β → BoxNoSig sees β →
      ∀ u : ℕ → V, Function.Bijective u → ∀ᵐ p ∂play (onColours β),
        Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have T := limit_iff_bounded_cliques (sees := sees) hirr
  constructor
  · intro h β _ hβ u hu
    have T13 := T.out 1 3
    exact T13.1 h (onColours β) inferInstance (onColours_noSig hβ) u hu
  · intro h
    have T14 := T.out 1 4
    refine T14.2 fun f hf u hu => ?_
    obtain ⟨hm, hns, he⟩ := strategyBox_spec hf
    have h1 := h _ hm hns u hu
    rw [he, play, Measure.compProd_deterministic] at h1
    exact (ae_of_ae_map (measurable_id.prodMk hf.meas).aemeasurable h1).exists

/-! ## Blocks -/

variable {ι : Type*}

/-- The cell of a player: its block together with the dyadic range of its place in `u`. -/
noncomputable def cell (b : V → ι) (u : ℕ → V) (v : V) : Option ℕ × ι :=
  (if h : ∃ m, u m = v then some (Nat.log 2 h.choose) else none, b v)

lemma cell_u (b : V → ι) {u : ℕ → V} (hu : Function.Injective u) (m : ℕ) :
    cell b u (u m) = (some (Nat.log 2 m), b (u m)) := by
  have h : ∃ m', u m' = u m := ⟨m, rfl⟩
  have : h.choose = m := hu h.choose_spec
  simp only [cell, h, dite_true, this]

/-- A player whose cell is finite: the other players of its cell. -/
noncomputable def mates (b : V → ι) (u : ℕ → V) (v : V) : Finset V :=
  if h : ∃ m, u m = v then
    ((Finset.range (2 ^ (Nat.log 2 h.choose + 1))).image u).filter
      fun w => w ≠ v ∧ cell b u w = cell b u v
  else ∅

/-- Guess the colour that makes the number of red hats in the cell even. -/
noncomputable def parityCell (b : V → ι) (u : ℕ → V) (x : V → Bool) : V → Bool :=
  fun v => decide (Odd ((mates b u v).filter fun w => x w = true).card)

lemma parityCell_isStrategy {b : V → ι} (hB : ∀ v w, v ≠ w → b v = b w → sees v w)
    (u : ℕ → V) : IsStrategy sees (parityCell b u) := by
  have hsee : ∀ v, ∀ w ∈ mates b u v, sees v w := by
    intro v w hw
    unfold mates at hw
    split at hw
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
      exact hB v w h1.symm (congrArg Prod.snd h2).symm
    · simp at hw
  have loc : ∀ v (x y : V → Bool), (∀ w ∈ mates b u v, x w = y w) →
      parityCell b u x v = parityCell b u y v := by
    intro v x y h
    unfold parityCell
    rw [Finset.filter_congr fun w hw => by rw [h w hw]]
  refine ⟨Measurable.of_eval fun v => ?_, fun v x y h => loc v x y fun w hw => h w (hsee v w hw)⟩
  have : (fun x => parityCell b u x v) = (fun c : mates b u v → Bool =>
      parityCell b u (fun w => if hw : w ∈ mates b u v then c ⟨w, hw⟩ else false) v) ∘
      (mates b u v).restrict := by
    funext x
    exact loc v _ _ fun w hw => by simp [hw, Finset.restrict]
  rw [this]
  exact (measurable_of_countable _).comp (measurable_restr _)

/-- The whole cell of the player at place `m`. -/
noncomputable def whole (b : V → ι) (u : ℕ → V) (m : ℕ) : Finset V :=
  insert (u m) (mates b u (u m))

lemma mem_whole {b : V → ι} {u : ℕ → V} (hu : Function.Injective u) (m m' : ℕ)
    (hc : cell b u (u m') = cell b u (u m)) : u m' ∈ whole b u m := by
  unfold whole
  rw [Finset.mem_insert]
  by_cases e : u m' = u m
  · exact Or.inl e
  refine Or.inr ?_
  have h : ∃ k, u k = u m := ⟨m, rfl⟩
  have hk : h.choose = m := hu h.choose_spec
  rw [cell_u b hu, cell_u b hu] at hc
  have hl : Nat.log 2 m' = Nat.log 2 m := Option.some.inj (congrArg Prod.fst hc)
  unfold mates
  rw [dite_eq_left h, Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨m', Finset.mem_range.2 ?_, rfl⟩, e, ?_⟩
  · rw [hk, ← hl]; exact Nat.lt_pow_succ_log_self one_lt_two _
  · rw [cell_u b hu, cell_u b hu]; exact hc

/-- One fair coin for each block: the chance of a large run is at least `2^-(coverNum+1)`. -/
lemma coin_mass (b : V → ι) (u : ℕ → V) (r : ℕ) {δ : ℝ} (h1 : δ ≤ 1) :
    (1 / 2 : ℝ) ^ (coverNum b u r δ + 1) ≤ (coinLaw b).real (bad u r δ) := by
  obtain ⟨H, hH, hc⟩ := coverNum_spec b u r h1
  let I := Finset.Ico (2 ^ r) (2 ^ (r + 1))
  let R : (ι → Bool) → ℝ := fun c => ∑ n ∈ I with b (u n) ∉ H, sgn (b (u n)) c
  have mR : Measurable R := Finset.measurable_fun_sum _ fun n _ => measurable_sgn _
  let G : Set (ι → Bool) := pat H fun _ => true
  let E : Set (ι → Bool) := G ∩ {c | 0 ≤ R c}
  have mE : MeasurableSet E := (measurableSet_pat _ _).inter (measurableSet_le measurable_const mR)
  have pf := measurePreserving_flipOff H
  have hG : (hats ι).real G = (1 / 2) ^ coverNum b u r δ := by
    rw [Measure.real, hats_pat, hH]; simp
  have hRf (c : ι → Bool) : R (flipOff H c) = -R c := by
    simp only [R]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := (Finset.mem_filter.1 hn).2
    cases hc : c (b (u n)) <;> simp [sgn, flipOff, this, hc]
  have cov : G ⊆ E ∪ flipOff H ⁻¹' E := by
    intro c hcG
    rcases le_total 0 (R c) with h | h
    · exact Or.inl ⟨hcG, h⟩
    · refine Or.inr ⟨fun k hk => ?_, ?_⟩
      · have := hcG k hk
        simpa [flipOff, hk] using this
      · change 0 ≤ R (flipOff H c)
        rw [hRf]; linarith
  have h2 : (hats ι).real G ≤ 2 * (hats ι).real E := by
    refine (measureReal_mono cov).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_def (s := flipOff H ⁻¹' E), pf.measure_preimage mE.nullMeasurableSet,
      ← measureReal_def]
    linarith
  have h3 : E ⊆ (fun (c : ι → Bool) v => c (b v)) ⁻¹' bad u r δ := by
    rintro c ⟨hcG, hcR⟩
    refine ⟨2 ^ (r + 1), Finset.mem_Icc.2 ⟨Nat.pow_le_pow_right two_pos r.le_succ, le_rfl⟩, ?_⟩
    have e : run u (2 ^ r) (2 ^ (r + 1)) (fun v => c (b v)) = (covered b u r H).card + R c := by
      have e1 : ∑ n ∈ covered b u r H, sgn (b (u n)) c = (covered b u r H).card := by
        rw [Finset.sum_congr rfl fun n hn => show sgn (b (u n)) c = 1 by
          have := hcG _ (Finset.mem_filter.1 hn).2
          simp [sgn, this]]
        simp
      rw [← e1]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hcR' : 0 ≤ R c := hcR
    rw [e]
    exact le_trans (by linarith) (le_abs_self _)
  rw [coinLaw, map_measureReal_apply (measurable_lift b) (measurableSet_bad u r δ)]
  refine le_trans ?_ (measureReal_mono h3)
  rw [pow_succ, ← hG]
  linarith

/-- A probability on sign patterns that is unchanged by every single flip is that of fair coins. -/
lemma eq_hats_of_flip {K : Type*} (μ : Measure (K → Bool)) [IsProbabilityMeasure μ]
    (h : ∀ k, μ.map (flip1 k) = μ) : μ = hats K :=
  sightSym_eq_hats (sees := fun _ _ => False)
    (fun _ hF => ⟨hF.choose, hF.choose_spec, fun _ _ => id⟩) μ fun F i _ _ => by rw [h i]

/-- If the block series diverges, the parity strategy on the cells fails for almost every
colouring. -/
theorem parity_fails {b : V → ι} {u : ℕ → V} (hu : Function.Injective u) {δ : ℝ} (hδ : 0 < δ)
    (h1 : δ ≤ 1) (h : ¬ Summable fun r => (1 / 2 : ℝ) ^ coverNum b u r δ) :
    ∀ᵐ x ∂hats V,
      ¬ Tendsto (fun n : ℕ => (winCount u n (x, parityCell b u x) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  let K := Set.range fun m => cell b u (u m)
  let b' : V → K := fun v => if hv : ∃ m, u m = v
    then ⟨cell b u v, hv.choose, congrArg (cell b u) hv.choose_spec⟩
    else ⟨cell b u (u 0), 0, rfl⟩
  have hb' (m : ℕ) : b' (u m) = ⟨cell b u (u m), m, rfl⟩ := by
    have : ∃ m', u m' = u m := ⟨m, rfl⟩
    simp only [b', dite_eq_left this]
  let rep : K → ℕ := fun k => k.2.choose
  have hrep (k : K) : cell b u (u (rep k)) = k.1 := k.2.choose_spec
  let Φ : (V → Bool) → K → Bool := fun x k =>
    decide (¬ Odd ((whole b u (rep k)).filter fun w => x w = true).card)
  have mΦ : Measurable Φ := by
    refine Measurable.of_eval fun k => ?_
    have loc : ∀ x y : V → Bool, (∀ w ∈ whole b u (rep k), x w = y w) → Φ x k = Φ y k := by
      intro x y h
      simp only [Φ]
      rw [Finset.filter_congr fun w hw => by rw [h w hw]]
    have : (fun x => Φ x k) = (fun c : whole b u (rep k) → Bool =>
        Φ (fun w => if hw : w ∈ whole b u (rep k) then c ⟨w, hw⟩ else false) k) ∘
        (whole b u (rep k)).restrict := by
      funext x
      exact loc x _ fun w hw => by simp [hw, Finset.restrict]
    rw [this]
    exact (measurable_of_countable _).comp (measurable_restr _)
  -- a member of a cell is in the whole cell of its representative, and in no other
  have mem (k : K) (w : V) (hw : w ∈ whole b u (rep k)) : cell b u w = k.1 := by
    rcases Finset.mem_insert.1 hw with e | hw
    · rw [e, hrep]
    · have ex : ∃ m, u m = u (rep k) := ⟨rep k, rfl⟩
      unfold mates at hw
      rw [dite_eq_left ex] at hw
      rw [(Finset.mem_filter.1 hw).2.2, hrep]
  have own (k : K) : u (rep k) ∈ whole b u (rep k) := Finset.mem_insert_self _ _
  have hΦflip (k : K) (x : V → Bool) : Φ (flip1 (u (rep k)) x) = flip1 k (Φ x) := by
    funext l
    by_cases e : l = k
    · subst e
      have key : ∀ s : Finset V, u (rep l) ∈ s →
          (Odd (s.filter fun w => flip1 (u (rep l)) x w = true).card ↔
            ¬ Odd (s.filter fun w => x w = true).card) := by
        intro s hs
        have e1 : (s.erase (u (rep l))).filter (fun w => flip1 (u (rep l)) x w = true)
            = (s.erase (u (rep l))).filter fun w => x w = true := by
          refine Finset.filter_congr fun w hw => ?_
          simp [flip1, Finset.ne_of_mem_erase hw]
        have split : ∀ y : V → Bool, (s.filter fun w => y w = true).card
            = ((s.erase (u (rep l))).filter fun w => y w = true).card
              + if y (u (rep l)) = true then 1 else 0 := by
          intro y
          conv_lhs => rw [← Finset.insert_erase hs]
          rw [Finset.filter_insert]
          split
          · rw [Finset.card_insert_of_notMem (by simp)]
          · rfl
        rw [split, split x, e1]
        have : flip1 (u (rep l)) x (u (rep l)) = !x (u (rep l)) := by simp [flip1]
        rw [this]
        cases x (u (rep l)) <;> simp [Nat.odd_add_one]
      change Φ (flip1 (u (rep l)) x) l = flip1 l (Φ x) l
      have e2 : flip1 l (Φ x) l = !(Φ x l) := by simp [flip1]
      rw [e2]
      simp only [Φ, key _ (own l), decide_not, Bool.not_not]
    · have hn : u (rep k) ∉ whole b u (rep l) := fun hw => e <| Subtype.ext <| by
        rw [← mem l _ hw, hrep]
      have : ((whole b u (rep l)).filter fun w => flip1 (u (rep k)) x w = true)
          = (whole b u (rep l)).filter fun w => x w = true := by
        refine Finset.filter_congr fun w hw => ?_
        have : w ≠ u (rep k) := fun h => hn (h ▸ hw)
        simp [flip1, this]
      change Φ (flip1 (u (rep k)) x) l = flip1 k (Φ x) l
      have e2 : flip1 k (Φ x) l = Φ x l := by simp [flip1, e]
      rw [e2]
      exact congrArg (fun s : Finset V => decide (¬Odd s.card)) this
  have : IsProbabilityMeasure ((hats V).map Φ) :=
    ⟨by rw [Measure.map_apply mΦ .univ]; simp⟩
  have lawΦ : (hats V).map Φ = hats K := by
    refine eq_hats_of_flip _ fun k => ?_
    rw [Measure.map_map (measurable_flip1 k) mΦ]
    have : flip1 k ∘ Φ = Φ ∘ flip1 (u (rep k)) := by funext x; exact (hΦflip k x).symm
    rw [this, ← Measure.map_map mΦ (measurable_flip1 _), hats_map_flip1]
  -- the wins of the players of `u` are the parities of their cells
  have hwin (x : V → Bool) (m : ℕ) : wins (x, parityCell b u x) (u m) = Φ x (b' (u m)) := by
    have hw : whole b u (rep (b' (u m))) = whole b u m := by
      have hc : cell b u (u (rep (b' (u m)))) = cell b u (u m) := by rw [hrep, hb']
      have hr : rep (b' (u m)) = rep ⟨cell b u (u m), m, rfl⟩ := by rw [hb']
      have ex (j : ℕ) : ∃ i, u i = u j := ⟨j, rfl⟩
      have ch (j : ℕ) : (ex j).choose = j := hu (ex j).choose_spec
      have hl : Nat.log 2 (rep (b' (u m))) = Nat.log 2 m := by
        rw [cell_u b hu, cell_u b hu] at hc
        exact Option.some.inj (congrArg Prod.fst hc)
      ext w
      simp only [whole, Finset.mem_insert, mates, dite_eq_left (ex _), ch, Finset.mem_filter, hl, hc]
      constructor
      · rintro (e | ⟨h1, -, h3⟩)
        · by_cases e' : w = u m
          · exact Or.inl e'
          · refine Or.inr ⟨Finset.mem_image.2 ⟨_, Finset.mem_range.2 ?_, e.symm⟩, e', e ▸ hc⟩
            rw [← hl]; exact Nat.lt_pow_succ_log_self one_lt_two _
        · by_cases e' : w = u m
          · exact Or.inl e'
          · exact Or.inr ⟨h1, e', h3⟩
      · rintro (e | ⟨h1, -, h3⟩)
        · by_cases e' : w = u (rep (b' (u m)))
          · exact Or.inl e'
          · refine Or.inr ⟨Finset.mem_image.2 ⟨m, Finset.mem_range.2
              (Nat.lt_pow_succ_log_self one_lt_two _), e.symm⟩, e', e ▸ rfl⟩
        · by_cases e' : w = u (rep (b' (u m)))
          · exact Or.inl e'
          · exact Or.inr ⟨h1, e', h3⟩
    have nm : u m ∉ mates b u (u m) := by
      have ex : ∃ i, u i = u m := ⟨m, rfl⟩
      unfold mates
      rw [dite_eq_left ex]
      simp
    change decide (parityCell b u x (u m) = x (u m))
      = decide (¬ Odd ((whole b u (rep (b' (u m)))).filter fun w => x w = true).card)
    rw [hw, whole, Finset.filter_insert]
    unfold parityCell
    cases hx : x (u m)
    · simp
    · rw [ite_eq_left rfl, Finset.card_insert_of_notMem (by simp [nm])]
      simp [Nat.odd_add_one, - Nat.not_odd_iff_even]
  -- the cells of different ranges are independent
  let rg : K → ℕ := fun k => k.1.1.getD 0
  let L : (K → Bool) → V → Bool := fun c v => c (b' v)
  have mL : Measurable L := measurable_lift b'
  let S : ℕ → Set (K → Bool) := fun r => L ⁻¹' bad u r δ
  have mS (r : ℕ) : MeasurableSet (S r) := mL (measurableSet_bad u r δ)
  have rgb (m : ℕ) : rg (b' (u m)) = Nat.log 2 m := by
    simp only [rg, hb', cell_u b hu, Option.getD_some]
  have runL (r n : ℕ) (hn : n ≤ 2 ^ (r + 1)) (c d : K → Bool)
      (hcd : ∀ k, rg k = r → c k = d k) : run u (2 ^ r) n (L c) = run u (2 ^ r) n (L d) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    have : Nat.log 2 m = r := Nat.log_eq_of_pow_le_of_lt_pow hm.1 (hm.2.trans_le hn)
    simp only [sgn, L, hcd _ ((rgb m).trans this)]
  let glue : (ℕ → K → Bool) → K → Bool := fun ω k => ω (rg k) k
  have mg : Measurable glue := Measurable.of_eval fun k =>
    (measurable_pi_apply k).comp (measurable_pi_apply (rg k))
  have loc (r : ℕ) (ω : ℕ → K → Bool) : glue ω ∈ S r ↔ ω r ∈ S r := by
    refine exists_congr fun n => and_congr_right fun hn => ?_
    rw [runL r n (Finset.mem_Icc.1 hn).2 (glue ω) (ω r) fun k hk => by simp only [glue, hk]]
  let P := Measure.infinitePi fun _ : ℕ => hats K
  have : IsProbabilityMeasure (P.map glue) := ⟨by rw [Measure.map_apply mg .univ]; simp⟩
  have lawg : P.map glue = hats K := by
    refine eq_hats_of_flip _ fun k => ?_
    let τ : ℕ → (K → Bool) → K → Bool := fun r c => if r = rg k then flip1 k c else c
    have mτ (r : ℕ) : Measurable (τ r) := by
      by_cases e : r = rg k
      · have : τ r = flip1 k := by funext c; simp [τ, e]
        rw [this]; exact measurable_flip1 k
      · have : τ r = id := by funext c; simp [τ, e]
        rw [this]; exact measurable_id
    have mT : Measurable fun (ω : ℕ → K → Bool) r => τ r (ω r) :=
      Measurable.of_eval fun r => (mτ r).comp (measurable_pi_apply r)
    have pT : P.map (fun ω r => τ r (ω r)) = P := by
      rw [show P = Measure.infinitePi fun _ : ℕ => hats K from rfl,
        Measure.infinitePi_map_pi (μ := fun _ => hats K) (f := τ) mτ]
      congr 1
      funext r
      by_cases e : r = rg k
      · have : τ r = flip1 k := by funext c; simp [τ, e]
        rw [this, hats_map_flip1]
      · have : τ r = id := by funext c; simp [τ, e]
        rw [this, Measure.map_id]
    have : flip1 k ∘ glue = glue ∘ fun ω r => τ r (ω r) := by
      funext ω l
      by_cases e : l = k
      · subst e; simp [glue, τ, flip1]
      · by_cases e' : rg l = rg k
        · simp [glue, τ, flip1, e, e']
        · simp [glue, τ, flip1, e, e']
    rw [Measure.map_map (measurable_flip1 k) mg, this, ← Measure.map_map mg mT, pT]
  have ind := indep_events (V := K) (fun _ => hats K) mS
  have e1 (r : ℕ) : P {ω : ℕ → K → Bool | ω r ∈ S r} = hats K (S r) := by
    conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : ℕ => hats K) r]
    rw [Measure.map_apply (measurable_pi_apply r) (mS r)]
    rfl
  have mass (r : ℕ) : (1 / 2 : ℝ) ^ (coverNum b u r δ + 1) ≤ (hats K).real (S r) := by
    have le : coverNum b' u r δ ≤ coverNum b u r δ := by
      classical
      obtain ⟨H, hH, hc⟩ := coverNum_spec b u r h1
      let H' : Finset K := ((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => b (u n) ∈ H).image
        fun n => b' (u n)
      have card : H'.card ≤ H.card := by
        have : H'.card ≤ (H.image fun i => ((some r : Option ℕ), i)).card := by
          refine Finset.card_le_card_of_injOn (fun k => k.1) (fun k hk => ?_)
            Subtype.val_injective.injOn
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
          rw [Finset.mem_Ico] at hn1
          refine Finset.mem_image.2 ⟨b (u n), hn2, ?_⟩
          rw [hb']
          change _ = cell b u (u n)
          rw [cell_u b hu, Nat.log_eq_of_pow_le_of_lt_pow hn1.1 hn1.2]
        exact this.trans Finset.card_image_le
      refine le_trans (R4.H4.Blocks.coverNum_le (H := H') (hc.trans ?_)) (card.trans hH.le)
      refine Nat.cast_le.2 (Finset.card_le_card fun n hn => ?_)
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
      simp only [covered, Finset.mem_filter]
      exact ⟨hn1, Finset.mem_image.2 ⟨n, Finset.mem_filter.2 ⟨hn1, hn2⟩, rfl⟩⟩
    have m := coin_mass b' u r h1
    rw [coinLaw, map_measureReal_apply mL (measurableSet_bad u r δ)] at m
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans m
  have inf : ∑' r, P {ω : ℕ → K → Bool | ω r ∈ S r} = ∞ := by
    by_contra hc
    simp_rw [e1] at hc
    have := (ENNReal.summable_toReal hc).mul_left 2
    refine h (this.of_nonneg_of_le (fun r => by positivity) fun r => ?_)
    have := mass r
    rw [pow_succ, Measure.real] at this
    linarith
  have bc := measure_limsup_eq_one (μ := P) (fun r => measurable_pi_apply r (mS r)) ind inf
  have io : ∀ᵐ ω ∂P, ∃ᶠ r in atTop, glue ω ∈ S r := by
    have ml : MeasurableSet (limsup (fun r => {ω : ℕ → K → Bool | ω r ∈ S r}) atTop) :=
      MeasurableSet.measurableSet_limsup fun r => measurable_pi_apply r (mS r)
    filter_upwards [(prob_compl_eq_zero_iff ml).2 bc |> measure_eq_zero_iff_ae_notMem.1] with ω hω
    rw [Set.mem_compl_iff, not_not, mem_limsup_iff_frequently_mem] at hω
    exact hω.mono fun r hr => (loc r ω).2 hr
  have io2 : ∀ᵐ c ∂hats K, ∃ᶠ r in atTop, c ∈ S r := by
    rw [← lawg]
    refine (ae_map_iff mg.aemeasurable ?_).2 io
    have : {c : K → Bool | ∃ᶠ r in atTop, c ∈ S r} = limsup S atTop := by
      ext c; exact mem_limsup_iff_frequently_mem.symm
    rw [this]
    exact MeasurableSet.measurableSet_limsup mS
  rw [← lawΦ] at io2
  filter_upwards [ae_of_ae_map mΦ.aemeasurable io2] with x hx ht
  have ht' := run_of_share (p := (x, parityCell b u x)) ht
  have same (n : ℕ) : run u 0 n (wins (x, parityCell b u x)) = run u 0 n (L (Φ x)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [sgn, L, hwin]
  simp only [same] at ht'
  obtain ⟨r, hr1, hr2⟩ := (hx.and_eventually (not_bad_of_tendsto ht' hδ)).exists
  exact hr2 hr1

/-- **The closed form for blocks holds word for word for full boxes.** -/
theorem box_blocks_iff {b : V → ι} (hb : CycleBreaking sees b)
    (hB : ∀ v w, v ≠ w → b v = b w → sees v w) {u : ℕ → V} (hu : Function.Injective u) :
    (∀ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β → BoxNoSig sees β →
      ∀ᵐ p ∂play (onColours β),
        Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2))) ↔
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Summable fun r => (1 / 2 : ℝ) ^ coverNum b u r δ := by
  constructor
  · intro h δ hδ h1
    by_contra hc
    have hf := parityCell_isStrategy hB u
    obtain ⟨hm, hns, he⟩ := strategyBox_spec hf
    have h2 := h _ hm hns
    rw [he, play, Measure.compProd_deterministic] at h2
    obtain ⟨x, hx1, hx2⟩ := ((ae_of_ae_map (measurable_id.prodMk hf.meas).aemeasurable h2).and
      (parity_fails hu hδ h1 hc)).exists
    exact hx2 hx1
  · intro h β _ hβ
    exact almost_sure_of_summable hb hu h (onColours β) (onColours_noSig hβ)

/-- Non-vacuity: one block for each player, with no sight at all. -/
theorem blocks_hypotheses :
    CycleBreaking (fun _ _ : ℕ => False) (id : ℕ → ℕ) ∧
      (∀ v w : ℕ, v ≠ w → id v = id w → False) ∧ Function.Injective (id : ℕ → ℕ) :=
  ⟨fun _ hF _ => ⟨hF.choose, hF.choose_spec, fun _ _ => id⟩, fun _ _ h e => h e,
    Function.injective_id⟩

end R5.H5L.BoxLimit

#print axioms R5.H5L.BoxLimit.box_limit_iff_bounded_cliques
#print axioms R5.H5L.BoxLimit.box_blocks_iff
#print axioms R5.H5L.BoxLimit.parity_fails
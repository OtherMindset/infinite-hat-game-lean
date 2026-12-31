import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace HatGame

/-- Infinite binary sequences: hat colours, one player's input, and joint outputs. -/
abbrev Seq := ℕ → Bool

/-- An empirical model (Def. 2.2 of the Comment) for parties `ℕ`, inputs `Seq`, outputs `Bool`:
a probability measure on joint outputs for each joint input. Nothing is asked of the
dependence on the joint input. -/
structure Model where
  law : (ℕ → Seq) → Measure Seq
  prob : ∀ x, IsProbabilityMeasure (law x)

/-- No-signalling, Def. 2.3 / Eq. (1) of the Comment: the marginals of `e_x` and `e_y` on the
set of parties whose inputs agree are equal. -/
def Model.NoSignalling (e : Model) : Prop :=
  ∀ x y : ℕ → Seq,
    (e.law x).map (Set.domRestrict {j | x j = y j}) = (e.law y).map (Set.domRestrict {j | x j = y j})

/-- The game's joint input: player `j` receives `(x_{j+1}, x_{j+2}, ...)`. -/
def tails (x : Seq) : ℕ → Seq := fun j i => x (j + 1 + i)

/-- (M): measurability along the inputs that the game uses. -/
def Model.MeasurableAlong (e : Model) : Prop := Measurable fun x : Seq => e.law (tails x)

/-- (T): no-signalling for the tail sets `{k | j ≤ k}` of players, along the game's inputs. -/
def Model.TailNoSignalling (e : Model) : Prop :=
  ∀ (j : ℕ) (x y : Seq), (∀ k, j ≤ k → tails x k = tails y k) →
    (e.law (tails x)).map (Set.domRestrict {k | j ≤ k}) =
      (e.law (tails y)).map (Set.domRestrict {k | j ≤ k})

/-- The fair coin on `Bool`. -/
noncomputable def fair : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Independent fair hats. -/
noncomputable def coin : Measure Seq := Measure.infinitePi fun _ => fair

/-- The Markov kernel from hats to outputs given by a model satisfying (M). -/
noncomputable def Model.kernel (e : Model) (h : e.MeasurableAlong) : Kernel Seq Seq :=
  ⟨fun x => e.law (tails x), h⟩

/-- The law of (hats, outputs): `P(dx, da) = coin(dx) e_{tails x}(da)`. -/
noncomputable def Model.game (e : Model) (h : e.MeasurableAlong) : Measure (Seq × Seq) :=
  coin ⊗ₘ e.kernel h

/-- The pattern of winners: entry `j` is `true` when player `j`'s output is the hat colour. -/
def winners (p : Seq × Seq) : Seq := fun j => decide (p.2 j = p.1 j)

/-- The score `s_j` of the 2025 derivation: `1` for a win and `-1` for a loss. -/
noncomputable def score (j : ℕ) (p : Seq × Seq) : ℝ := if p.2 j = p.1 j then 1 else -1

/-- Change the hat of player `j` only. -/
def flip (j : ℕ) (x : Seq) : Seq := fun i => (if i = j then not else id) (x i)

lemma fair_apply (B : Set Bool) :
    fair B = 2⁻¹ * B.indicator 1 true + 2⁻¹ * B.indicator 1 false := by
  simp [fair]

instance : IsProbabilityMeasure fair :=
  ⟨by simp [fair_apply, ENNReal.inv_two_add_inv_two]⟩

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

instance (e : Model) (h : e.MeasurableAlong) : IsMarkovKernel (e.kernel h) :=
  ⟨fun x => e.prob (tails x)⟩

instance (e : Model) (h : e.MeasurableAlong) : IsProbabilityMeasure (e.game h) := by
  unfold Model.game; infer_instance

lemma measurable_flip (j : ℕ) : Measurable (flip j) := by
  unfold flip
  exact Measurable.of_eval fun i => (measurable_of_countable _).comp (measurable_pi_apply i)

lemma measurable_winners : Measurable winners := by
  refine Measurable.of_eval fun j => ?_
  have : (fun p : Seq × Seq => winners p j) =
      (fun q : Bool × Bool => decide (q.2 = q.1)) ∘ fun p : Seq × Seq => (p.1 j, p.2 j) := rfl
  rw [this]
  exact (measurable_of_countable _).comp (by fun_prop)

lemma fair_map_not : fair.map not = fair := by
  ext B hB
  rw [Measure.map_apply (measurable_of_countable _) hB, fair_apply, fair_apply, add_comm]
  rfl

/-- The hats' law does not change when one hat is flipped. -/
lemma coin_map_flip (j : ℕ) : coin.map (flip j) = coin := by
  unfold coin flip
  rw [Measure.infinitePi_map_pi (μ := fun _ => fair)
    (f := fun i => if i = j then not else id) (fun i => measurable_of_countable _)]
  congr 1
  funext i
  split_ifs
  · exact fair_map_not
  · exact Measure.map_id

lemma input_flip (j : ℕ) (x : Seq) (k : ℕ) (hk : j ≤ k) : tails (flip j x) k = tails x k := by
  funext i
  have : k + 1 + i ≠ j := by omega
  simp [tails, flip, this]

/-- The only consequence of no-signalling that the proof uses, for a kernel from hats to
outputs: for each `j` and almost every `x`, flipping hat `j` does not change the joint law of
the outputs of the players `k ≥ j`. -/
def FlipInvariant (κ : Kernel Seq Seq) : Prop :=
  ∀ j : ℕ, ∀ᵐ x ∂coin, (κ (flip j x)).map (Set.domRestrict {k | j ≤ k}) =
    (κ x).map (Set.domRestrict {k | j ≤ k})

/-- An event on the winners among players in `F ⊆ {k | j ≤ k}`. -/
def ev (F : Finset ℕ) (t : ℕ → Set Bool) : Set (Seq × Seq) := {p | ∀ k ∈ F, winners p k ∈ t k}

lemma measurableSet_ev (F : Finset ℕ) (t : ℕ → Set Bool) : MeasurableSet (ev F t) := by
  have : ev F t = ⋂ k ∈ F, (fun p => winners p k) ⁻¹' t k := by ext p; simp [ev]
  rw [this]
  exact F.measurableSet_biInter fun k _ =>
    ((measurable_pi_apply k).comp measurable_winners) (Set.toFinite _).measurableSet

/-- Flip symmetry: replacing the event `s_j ∈ B` by `s_j ∈ not⁻¹ B`, while keeping an event on
later players, does not change the probability. -/
lemma ev_flip (κ : Kernel Seq Seq) [IsMarkovKernel κ] (hκ : FlipInvariant κ)
    (j : ℕ) (F : Finset ℕ) (hF : ∀ k ∈ F, j ≤ k) (t t' : ℕ → Set Bool)
    (hj : t' j = not ⁻¹' t j) (ht : ∀ k, k ≠ j → t' k = t k) :
    (coin ⊗ₘ κ) (ev F t) = (coin ⊗ₘ κ) (ev F t') := by
  rw [Measure.compProd_apply (measurableSet_ev F t), Measure.compProd_apply (measurableSet_ev F t')]
  have hm : Measurable fun x => κ x (Prod.mk x ⁻¹' ev F t) :=
    Kernel.measurable_kernel_prodMk_left (measurableSet_ev F t)
  conv_lhs => rw [← coin_map_flip j]
  rw [lintegral_map hm (measurable_flip j)]
  refine lintegral_congr_ae ?_
  filter_upwards [hκ j] with x hx
  have hset : Prod.mk (flip j x) ⁻¹' ev F t = Prod.mk x ⁻¹' ev F t' := by
    ext a
    simp only [ev, Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall₂_congr fun k _ => ?_
    by_cases hkj : k = j
    · subst hkj
      rw [hj, Set.mem_preimage]
      have : winners (flip k x, a) k = !winners (x, a) k := by
        have hb : ∀ b c : Bool, decide (b = !c) = !decide (b = c) := by decide
        simpa [winners, flip] using hb (a k) (x k)
      rw [this]
    · rw [ht k hkj]
      simp [winners, flip, hkj]
  let T : Set ({k | j ≤ k} → Bool) :=
    {c | ∀ k : {k | j ≤ k}, k.1 ∈ F → decide (c k = x k.1) ∈ t' k.1}
  have hT : MeasurableSet T := by
    have : T = ⋂ k : {k | j ≤ k}, {c | k.1 ∈ F → decide (c k = x k.1) ∈ t' k.1} := by
      ext c; simp [T]
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    have hk : Measurable fun c : {k | j ≤ k} → Bool => c k := measurable_pi_apply k
    exact measurableSet_preimage hk
      (Set.toFinite {b : Bool | k.1 ∈ F → decide (b = x k.1) ∈ t' k.1}).measurableSet
  have hpre : Prod.mk x ⁻¹' ev F t' = Set.domRestrict {k | j ≤ k} ⁻¹' T := by
    ext a
    simp only [ev, winners, T, Set.mem_preimage, Set.mem_ofPred_eq, Set.domRestrict_apply, Subtype.forall]
    exact ⟨fun h k _ hk => h k hk, fun h k hk => h k (hF k hk) hk⟩
  have hr : Measurable (Set.domRestrict {k | j ≤ k} : Seq → _) := by
    exact Measurable.of_eval fun k => measurable_pi_apply k.1
  rw [hset, hpre, ← Measure.map_apply hr hT, hx, Measure.map_apply hr hT]

/-- The conditional step: a player's result is a fair coin independent of the results of
finitely many later players. -/
lemma ev_insert (κ : Kernel Seq Seq) [IsMarkovKernel κ] (hκ : FlipInvariant κ)
    (j : ℕ) (F : Finset ℕ) (hF : ∀ k ∈ F, j < k) (t : ℕ → Set Bool) :
    (coin ⊗ₘ κ) (ev (insert j F) t) = fair (t j) * (coin ⊗ₘ κ) (ev F t) := by
  set P := coin ⊗ₘ κ
  have hjF : ∀ k ∈ F, k ≠ j := fun k hk => (hF k hk).ne'
  have key (b : Bool) : P (ev (insert j F) (Function.update t j {b})) =
      P (ev (insert j F) (Function.update t j {!b})) := by
    refine ev_flip κ hκ j (insert j F) (by simpa using fun k hk => (hF k hk).le) _ _ ?_ ?_
    · ext c; cases b <;> cases c <;> simp
    · intro k hk; simp [hk]
  have split : P (ev F t) = P (ev (insert j F) (Function.update t j {true})) +
      P (ev (insert j F) (Function.update t j {false})) := by
    rw [← measure_union ?_ (measurableSet_ev _ _)]
    · congr 1
      ext p
      have : ∀ b : Bool, (∀ k ∈ F, winners p k ∈ Function.update t j {b} k) ↔
          ∀ k ∈ F, winners p k ∈ t k := fun b =>
        forall₂_congr fun k hk => by simp [hjF k hk]
      simp only [ev, Set.mem_union, Set.mem_ofPred_eq, Finset.forall_mem_insert, this]
      cases winners p j <;> simp
    · rw [Set.disjoint_left]
      intro p h1 h2
      have h1 := h1 j (Finset.mem_insert_self _ _)
      have h2 := h2 j (Finset.mem_insert_self _ _)
      simp only [Function.update_self, Set.mem_singleton_iff] at h1 h2
      simp [h1] at h2
  have half (b : Bool) : P (ev (insert j F) (Function.update t j {b})) = 2⁻¹ * P (ev F t) := by
    have h1 := key true
    simp only [Bool.not_true] at h1
    rw [split, h1, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    cases b
    · rfl
    · exact h1
  have upd (B : Set Bool) (hB : t j = B) : Function.update t j B = t := by
    rw [← hB, Function.update_eq_self]
  rw [fair_apply]
  by_cases h1 : true ∈ t j <;> by_cases h0 : false ∈ t j
  · have hu : t j = Set.univ := by ext b; cases b <;> simp [h0, h1]
    have : ev (insert j F) t = ev F t := by
      ext p; simp [ev, hu]
    simp [this, h0, h1, ENNReal.inv_two_add_inv_two]
  · have hu : t j = {true} := by ext b; cases b <;> simp [h0, h1]
    have := half true
    rw [upd _ hu] at this
    simp [this, h0, h1]
  · have hu : t j = {false} := by ext b; cases b <;> simp [h0, h1]
    have := half false
    rw [upd _ hu] at this
    simp [this, h0, h1]
  · have hu : t j = ∅ := by ext b; cases b <;> simp [h0, h1]
    have : ev (insert j F) t = ∅ := by
      ext p; simp [ev, hu]
    simp [this, h0, h1]

/-- **Core theorem.** For a Markov kernel from hats to outputs that is flip-invariant, the
pattern of winners has the law of independent fair coins. -/
theorem winners_law_of_flipInvariant (κ : Kernel Seq Seq) [IsMarkovKernel κ]
    (hκ : FlipInvariant κ) : (coin ⊗ₘ κ).map winners = coin := by
  unfold coin
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_winners (.pi s.countable_toSet fun i _ => ht i)]
  change (coin ⊗ₘ κ) (ev s t) = _
  clear ht
  induction s using Finset.induction_on_min with
  | empty => simp [ev]
  | insert a s hs ih =>
    rw [ev_insert κ hκ a s hs t, ih, Finset.prod_insert fun h => (hs a h).false]

/-- Eq. (1) of the Comment gives no-signalling for tail sets along the game's inputs. -/
theorem Model.NoSignalling.tail {e : Model} (h : e.NoSignalling) : e.TailNoSignalling := by
  intro j x y hxy
  have hsub : {k | j ≤ k} ⊆ {k | tails x k = tails y k} := hxy
  have hc : (Set.domRestrict {k | j ≤ k} : Seq → _) =
      Set.domRestrict₂ (π := fun _ => Bool) hsub ∘ Set.domRestrict {k | tails x k = tails y k} := rfl
  have m1 : Measurable (Set.domRestrict {k | tails x k = tails y k} : Seq → _) :=
    Measurable.of_eval fun k => measurable_pi_apply k.1
  have m2 : Measurable (Set.domRestrict₂ (π := fun _ => Bool) hsub) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  rw [hc, ← Measure.map_map m2 m1, ← Measure.map_map m2 m1, h (tails x) (tails y)]

/-- The Comment's proposal (measurability on all joint inputs) implies (M). -/
theorem Model.measurableAlong_of_measurable {e : Model} (h : Measurable e.law) :
    e.MeasurableAlong :=
  h.comp (Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _)

/-- **Claim A, law of the winners.** Under (M) and (T) the pattern of winners has the law of
independent fair coins. -/
theorem winners_law (e : Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling) :
    (e.game hM).map winners = coin :=
  winners_law_of_flipInvariant (e.kernel hM) fun j =>
    ae_of_all _ fun x => hT j (flip j x) x fun k hk => input_flip j x k hk

/-- For any finite set of players and any prescribed results, the probability is `2^{-m}`. -/
theorem pattern_prob (e : Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling)
    (F : Finset ℕ) (ε : ℕ → Bool) :
    e.game hM {p | ∀ j ∈ F, winners p j = ε j} = 2⁻¹ ^ F.card := by
  have h : {p | ∀ j ∈ F, winners p j = ε j} = winners ⁻¹' (F : Set ℕ).pi fun j => {ε j} := by
    ext p; simp [Set.mem_pi]
  have hm : MeasurableSet ((F : Set ℕ).pi fun j => ({ε j} : Set Bool)) :=
    .pi F.countable_toSet fun i _ => measurableSet_singleton _
  rw [h, ← Measure.map_apply measurable_winners hm, winners_law e hM hT, coin,
    Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _]
  have : ∀ b : Bool, fair {b} = 2⁻¹ := by intro b; cases b <;> simp [fair_apply]
  simp [this]

/-- Independence of the win indicators, each of them a fair coin. -/
theorem winners_iIndepFun (e : Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling) :
    iIndepFun (fun j p => winners p j) (e.game hM) := by
  have hm (j : ℕ) : Measurable fun p => winners p j :=
    (measurable_pi_apply j).comp measurable_winners
  have h1 (j : ℕ) : (e.game hM).map (fun p => winners p j) = fair := by
    have : (fun p => winners p j) = (fun x : Seq => x j) ∘ winners := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply j) measurable_winners, winners_law e hM hT]
    exact Measure.infinitePi_map_eval (fun _ => fair) j
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  simp_rw [h1]
  exact winners_law e hM hT

/-- Each player wins with probability `1/2`. -/
theorem win_prob (e : Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling) (j : ℕ) :
    e.game hM {p | p.2 j = p.1 j} = 1 / 2 := by
  simpa [winners] using pattern_prob e hM hT {j} fun _ => true

lemma integral_fair (f : Bool → ℝ) : ∫ b, f b ∂fair = (f true + f false) / 2 := by
  have h (b : Bool) : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    Integrable.smul_measure .of_finite (by simp)
  rw [fair, integral_add_measure (h true) (h false), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp; ring

/-- The strong law for a function of the results. -/
lemma strong_law_winners (e : Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling)
    (f : Bool → ℝ) : ∀ᵐ p ∂e.game hM,
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (winners p j)) / n) atTop
        (𝓝 ((f true + f false) / 2)) := by
  have hf : Measurable f := measurable_of_countable f
  have hev (j : ℕ) : coin.map (fun x => x j) = fair := Measure.infinitePi_map_eval (fun _ => fair) j
  have hind : iIndepFun (fun (j : ℕ) (x : Seq) => f (x j)) coin :=
    iIndepFun_infinitePi (P := fun _ => fair) (X := fun _ => f) fun _ => hf
  have h := strong_law_ae_real (μ := coin) (fun j x => f (x j))
    ((integrable_map_measure hf.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).1
      (by rw [hev 0]; exact .of_finite))
    (fun i j hij => hind.indepFun hij)
    (fun i => ⟨(hf.comp (measurable_pi_apply i)).aemeasurable,
      (hf.comp (measurable_pi_apply 0)).aemeasurable, by
        have (j : ℕ) : coin.map (fun x => f (x j)) = fair.map f := by
          rw [← hev j, Measure.map_map hf (measurable_pi_apply j)]; rfl
        rw [this, this]⟩)
  have hint : ∫ x, f (x 0) ∂coin = (f true + f false) / 2 := by
    rw [← integral_fair, ← hev 0, integral_map (measurable_pi_apply 0).aemeasurable
      hf.aestronglyMeasurable]
  rw [hint, ← winners_law e hM hT] at h
  exact ae_of_ae_map measurable_winners.aemeasurable h

/-- The number of winners among players `0, ..., n-1`. -/
def numWinners (n : ℕ) (p : Seq × Seq) : ℕ := {j ∈ Finset.range n | p.2 j = p.1 j}.card

/-- **Claim A, the limit.** Under (M) and (T) the share of winners tends to `1/2` almost surely. -/
theorem share_tendsto_half (e : Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling) :
    ∀ᵐ p ∂e.game hM, Tendsto (fun n : ℕ => (numWinners n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  filter_upwards [strong_law_winners e hM hT fun b => if b then 1 else 0] with p hp
  simpa [numWinners, winners, Finset.sum_boole] using hp

/-- The same with the scores `±1`: `S_n / n → 0` almost surely. -/
theorem score_tendsto_zero (e : Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling) :
    ∀ᵐ p ∂e.game hM,
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, score j p) / n) atTop (𝓝 0) := by
  filter_upwards [strong_law_winners e hM hT fun b => if b then 1 else -1] with p hp
  simpa [score, winners] using hp

/-- The tail bound that the 2025 derivation takes from Azuma's theorem, here from independence. -/
theorem score_tail_bound (e : Model) (hM : e.MeasurableAlong) (hT : e.TailNoSignalling)
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (e.game hM).real {p | ε ≤ ∑ j ∈ Finset.range n, score j p} ≤ Real.exp (-ε ^ 2 / (2 * n)) := by
  let f : Bool → ℝ := fun b => if b then 1 else -1
  have hf : Measurable f := measurable_of_countable f
  have hs (j : ℕ) : score j = f ∘ fun p => winners p j := by
    funext p; simp [score, f, winners]
  have hm (j : ℕ) : Measurable fun p => winners p j :=
    (measurable_pi_apply j).comp measurable_winners
  have hind : iIndepFun score (e.game hM) := by
    have := (winners_iIndepFun e hM hT).comp (fun _ => f) fun _ => hf
    convert this using 2
    exact hs _
  have h0 (j : ℕ) : ∫ p, score j p ∂e.game hM = 0 := by
    have h1 : (e.game hM).map (fun p => winners p j) = fair := by
      have : (fun p => winners p j) = (fun x : Seq => x j) ∘ winners := rfl
      rw [this, ← Measure.map_map (measurable_pi_apply j) measurable_winners, winners_law e hM hT]
      exact Measure.infinitePi_map_eval (fun _ => fair) j
    rw [hs j]
    change ∫ p, f (winners p j) ∂e.game hM = 0
    rw [← integral_map (hm j).aemeasurable hf.aestronglyMeasurable, h1, integral_fair]
    simp [f]
  have hsub (j : ℕ) : HasSubgaussianMGF (score j) 1 (e.game hM) := by
    have := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := e.game hM) (X := score j)
      (a := -1) (b := 1) (by rw [hs j]; exact (hf.comp (hm j)).aemeasurable)
      (ae_of_all _ fun p => by unfold score; split_ifs <;> norm_num) (h0 j)
    have h2 : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) = 1 := by
      have : ‖(1 : ℝ) - -1‖₊ = 2 := by ext; norm_num
      rw [this]; norm_num
    rwa [h2] at this
  have := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (n := n) (fun j _ => hsub j) hε
  simpa using this

/-- **The Comment's conjecture (Sec. 5), for the infinite hat game.** For every empirical model
that is no-signalling in the sense of Eq. (1) and measurable as a map from joint inputs to
distributions on joint outputs: the win indicators are independent, each player wins with
probability `1/2`, and the share of winners tends to `1/2` almost surely. -/
theorem comment_conjecture (e : Model) (hNS : e.NoSignalling) (hmeas : Measurable e.law) :
    let P := e.game (Model.measurableAlong_of_measurable hmeas)
    iIndepFun (fun j p => winners p j) P ∧
    (∀ j, P {p | p.2 j = p.1 j} = 1 / 2) ∧
    ∀ᵐ p ∂P, Tendsto (fun n : ℕ => (numWinners n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  ⟨winners_iIndepFun e _ hNS.tail, win_prob e _ hNS.tail, share_tendsto_half e _ hNS.tail⟩

/-- A model with input-dependent, perfectly correlated outputs: with one shared fair bit `r`,
every player `k` outputs `r ⊕ (first entry of its input)`. -/
noncomputable def sharedBit : Model where
  law x := (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun k => x k 0) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun k => !x k 0)
  prob x := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

theorem sharedBit_noSignalling : sharedBit.NoSignalling := by
  intro x y
  have hr : Measurable (Set.domRestrict {j | x j = y j} : Seq → _) :=
    Measurable.of_eval fun k => measurable_pi_apply k.1
  have h1 : Set.domRestrict {j | x j = y j} (fun k => x k 0) =
      Set.domRestrict {j | x j = y j} (fun k => y k 0) := by
    funext k; exact congrFun k.2 0
  have h2 : Set.domRestrict {j | x j = y j} (fun k => !x k 0) =
      Set.domRestrict {j | x j = y j} (fun k => !y k 0) := by
    funext k; exact congrArg not (congrFun k.2 0)
  simp only [sharedBit, Measure.map_add _ _ hr, Measure.map_smul _ hr.aemeasurable,
    Measure.map_dirac' hr, h1, h2]

theorem sharedBit_measurable : Measurable sharedBit.law := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have m1 : Measurable fun x : ℕ → Seq => (fun k => x k 0 : Seq) :=
    Measurable.of_eval fun k => (measurable_pi_apply 0).comp (measurable_pi_apply k)
  have m2 : Measurable fun x : ℕ → Seq => (fun k => !x k 0 : Seq) :=
    Measurable.of_eval fun k => (measurable_of_countable not).comp
      ((measurable_pi_apply 0).comp (measurable_pi_apply k))
  have hi : Measurable (s.indicator (1 : Seq → ℝ≥0∞)) := measurable_one.indicator hs
  simp only [sharedBit, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
    smul_eq_mul]
  exact ((hi.comp m1).const_mul _).add ((hi.comp m2).const_mul _)

/-- Non-vacuity: the hypotheses of `comment_conjecture` hold together for some model. -/
theorem hypotheses_satisfiable : ∃ e : Model, e.NoSignalling ∧ Measurable e.law :=
  ⟨sharedBit, sharedBit_noSignalling, sharedBit_measurable⟩

/-- Non-vacuity for the theorems stated under (M) and (T), and for the core theorem. -/
theorem weaker_hypotheses_satisfiable :
    (∃ e : Model, e.MeasurableAlong ∧ e.TailNoSignalling) ∧
      ∃ κ : Kernel Seq Seq, IsMarkovKernel κ ∧ FlipInvariant κ := by
  have hM := Model.measurableAlong_of_measurable sharedBit_measurable
  exact ⟨⟨sharedBit, hM, sharedBit_noSignalling.tail⟩, sharedBit.kernel hM, inferInstance,
    fun j => ae_of_all _ fun x =>
      sharedBit_noSignalling.tail j (flip j x) x fun k hk => input_flip j x k hk⟩

/-- A concrete case: with the shared bit, players 0 and 1 both win with probability `1/4`. -/
theorem sharedBit_both_win :
    sharedBit.game (Model.measurableAlong_of_measurable sharedBit_measurable)
      {p | p.2 0 = p.1 0 ∧ p.2 1 = p.1 1} = 1 / 4 := by
  have h := pattern_prob sharedBit (Model.measurableAlong_of_measurable sharedBit_measurable)
    sharedBit_noSignalling.tail {0, 1} fun _ => true
  have h2 : ({0, 1} : Finset ℕ).card = 2 := rfl
  have h4 : (2⁻¹ : ℝ≥0∞) ^ 2 = 1 / 4 := by
    rw [← ENNReal.inv_pow, one_div]; norm_num
  rw [h2, h4] at h
  simpa [winners] using h

end HatGame

#print axioms HatGame.comment_conjecture
#print axioms HatGame.winners_law_of_flipInvariant
#print axioms HatGame.winners_law
#print axioms HatGame.pattern_prob
#print axioms HatGame.share_tendsto_half
#print axioms HatGame.score_tendsto_zero
#print axioms HatGame.score_tail_bound
#print axioms HatGame.hypotheses_satisfiable
#print axioms HatGame.weaker_hypotheses_satisfiable
#print axioms HatGame.sharedBit_both_win
import LongTable.P_my952vmj_8cao4a
import LongTable.P_my98s0ws_a7ofvi
import LongTable.P_my96g2tc_zmnts3
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The game as printed in 2025 (inputs in [0,1], baker's map), and its match with the game on bits

Printed: Proc. R. Soc. A 481, 20240601, p. 4 Eq. (1.4) (baker's map), p. 5 Eq. (1.5) (the required
output) and p. 5, display before Eq. (1.8) (one-party no-signalling). Printed player `k = 1, 2, ...`
is player `j = k - 1` here: with `x_0` uniform on [0,1] and `x_(k+1) = B x_k`, player `j` receives
`x_(j+1)` and should output `2 x_j - x_(j+1)`.
All definitions that the main theorems use are in this file.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace R8.H8E.UnitInterval

/-- Eq. (1.4): `B x = 2x` if `x < 1/2`, and `2x - 1` otherwise. -/
noncomputable def baker (x : I) : I :=
  if h : (x : ℝ) < 1 / 2 then ⟨2 * x, by have := x.2.1; constructor <;> linarith⟩
  else ⟨2 * x - 1, by have := x.2.2; rw [not_lt] at h; constructor <;> linarith⟩

/-- `x_n`, the `n`-th iterate of the baker's map at the root `x_0`. -/
noncomputable def orbit (x0 : I) (n : ℕ) : I := baker^[n] x0

/-- The joint input of the game: player `j` receives `x_(j+1)`. -/
noncomputable def told (x0 : I) : ℕ → I := fun j => orbit x0 (j + 1)

/-- Eq. (1.5): the output of player `j`, as a number, is `2 x_j - x_(j+1)`. -/
def Correct (x0 : I) (a : ℕ → Bool) (j : ℕ) : Prop :=
  (if a j = true then (1 : ℝ) else 0) = 2 * (orbit x0 j : ℝ) - (orbit x0 (j + 1) : ℝ)

/-- The share of winners among the first `n` players. -/
noncomputable def share (x0 : I) (a : ℕ → Bool) (n : ℕ) : ℝ :=
  (open Classical in ({j ∈ Finset.range n | Correct x0 a j}.card : ℝ)) / n

/-- One party: the law of one output depends on that player's own input only. -/
def OnePartyNS (e : (ℕ → I) → Measure (ℕ → Bool)) : Prop :=
  ∀ (k : ℕ) (y y' : ℕ → I), y k = y' k →
    (e y).map (fun a => a k) = (e y').map (fun a => a k)

/-- Pairs: the joint law of two outputs depends on these two players' inputs only. -/
def PairNS (e : (ℕ → I) → Measure (ℕ → Bool)) : Prop :=
  ∀ (j k : ℕ) (y y' : ℕ → I), y j = y' j → y k = y' k →
    (e y).map (fun a => (a j, a k)) = (e y').map (fun a => (a j, a k))

/-- Eq. (2.1) of arXiv:2604.20756v2, with inputs in [0,1]. -/
def MultiPartyNS (e : (ℕ → I) → Measure (ℕ → Bool)) : Prop :=
  ∀ y y' : ℕ → I, (e y).map (Set.domRestrict {j | y j = y' j}) =
    (e y').map (Set.domRestrict {j | y j = y' j})

/-! ## The binary digits read off by the baker's map -/

/-- The first binary digit: `true` when `x ≥ 1/2`. -/
noncomputable def digit (x : I) : Bool := decide (1 / 2 ≤ (x : ℝ))

/-- All digits of `x`. -/
noncomputable def bits (x : I) : ℕ → Bool := fun n => digit (baker^[n] x)

lemma baker_val (x : I) : (baker x : ℝ) = 2 * x - if digit x = true then 1 else 0 := by
  unfold baker digit
  split_ifs with h1 h2 h2 <;> simp_all <;> linarith

lemma measurable_digit : Measurable digit := by
  refine measurable_to_bool ?_
  have : digit ⁻¹' {true} = {x : I | (1 / 2 : ℝ) ≤ x} := by ext x; simp [digit]
  rw [this]
  exact measurableSet_le measurable_const measurable_subtype_coe

lemma measurable_baker : Measurable baker := by
  refine Measurable.subtype_mk (f := fun x : I => (baker x : ℝ)) (h := fun x => (baker x).2) ?_
  simp only [baker_val]
  exact (measurable_subtype_coe.const_mul 2).sub
    ((Measurable.of_discrete (f := fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
      measurable_digit)

lemma measurable_bits : Measurable bits :=
  Measurable.of_eval fun n => measurable_digit.comp (measurable_baker.iterate n)

lemma measurable_told : Measurable told :=
  Measurable.of_eval fun j => measurable_baker.iterate (j + 1)

lemma bits_orbit (x : I) (m n : ℕ) : bits (orbit x m) n = bits x (m + n) := by
  simp only [bits, orbit, ← Function.iterate_add_apply, add_comm]

/-- The bits of the inputs in [0,1] are the inputs of the game on bits. -/
lemma bits_told (x : I) : (fun j => bits (told x j)) = HatClaimB.gameInput (bits x) := by
  funext j n
  exact bits_orbit x (j + 1) n

/-- The required output of Eq. (1.5) is the bit `j` of the root. No exception on a null set. -/
lemma correct_iff (x0 : I) (a : ℕ → Bool) (j : ℕ) : Correct x0 a j ↔ a j = bits x0 j := by
  have h : (orbit x0 (j + 1) : ℝ) = 2 * (orbit x0 j : ℝ) - if bits x0 j = true then 1 else 0 := by
    unfold orbit bits
    rw [Function.iterate_succ_apply', baker_val]
  unfold Correct
  rw [h]
  cases a j <;> cases bits x0 j <;> simp

lemma share_eq (x0 : I) (a : ℕ → Bool) (n : ℕ) :
    share x0 a n = HatClaimB.share n (bits x0, a) := by
  classical
  simp only [share, HatClaimB.share, HatClaimB.Wins, correct_iff, Finset.sum_boole]

lemma bits_injective : Function.Injective bits := by
  intro x y h
  have key : ∀ n : ℕ, (x : ℝ) - y = ((baker^[n] x : I) - (baker^[n] y : I) : ℝ) / 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hd : digit (baker^[n] x) = digit (baker^[n] y) := congrFun h n
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', baker_val, baker_val, hd, ih,
        pow_succ]
      field_simp
      ring
  have hb : ∀ n : ℕ, |(x : ℝ) - y| ≤ (1 / 2) ^ n := by
    intro n
    rw [key n, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), div_eq_mul_inv, one_div,
      inv_pow]
    refine mul_le_of_le_one_left (by positivity) ?_
    have h1 := (baker^[n] x).2
    have h2 := (baker^[n] y).2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h0 : |(x : ℝ) - y| ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hb
  exact Subtype.ext (sub_eq_zero.1 (abs_nonpos_iff.1 h0))

/-! ## The digits of a uniform root are independent fair bits -/

lemma vol_step (b : Bool) (A : Set I) :
    volume {x : I | digit x = b ∧ baker x ∈ A} = 2⁻¹ * volume A := by
  have half : ENNReal.ofReal |(2 : ℝ)⁻¹| = 2⁻¹ := by
    rw [abs_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have val (S : Set I) : volume S = volume ((Subtype.val : I → ℝ) '' S) :=
    comap_subtype_coe_apply measurableSet_Icc volume S
  rw [val, val A]
  cases b
  · have e : Subtype.val '' {x : I | digit x = false ∧ baker x ∈ A} =
        (fun r : ℝ => 2 * r) ⁻¹' (Subtype.val '' A \ {1}) := by
      ext r
      constructor
      · rintro ⟨x, ⟨hd, hx⟩, rfl⟩
        have hv := baker_val x
        rw [hd] at hv
        simp only [digit, decide_eq_false_iff_not, not_le] at hd
        refine ⟨⟨baker x, hx, by simpa using hv⟩, ?_⟩
        simp only [mem_singleton_iff]; intro h; linarith
      · rintro ⟨⟨y, hy, hyr⟩, h1⟩
        have hyr' : (y : ℝ) = 2 * r := hyr
        have h1' : 2 * r ≠ 1 := h1
        have hlt : r < 1 / 2 := by
          have := lt_of_le_of_ne (hyr' ▸ y.2.2) h1'; linarith
        have h0 : 0 ≤ r := by have := y.2.1; linarith
        have hd : digit ⟨r, h0, by linarith⟩ = false := by simpa [digit] using hlt
        refine ⟨⟨r, h0, by linarith⟩, ⟨hd, ?_⟩, rfl⟩
        have : baker ⟨r, h0, by linarith⟩ = y := by
          apply Subtype.ext; rw [baker_val, hd, hyr']; simp
        rw [this]; exact hy
    rw [e, Real.volume_preimage_mul_left (by norm_num), half,
      measure_sdiff_null (by simp)]
  · have e : Subtype.val '' {x : I | digit x = true ∧ baker x ∈ A} =
        (fun r : ℝ => 2 * r) ⁻¹' ((fun r : ℝ => r - 1) ⁻¹' (Subtype.val '' A)) := by
      ext r
      constructor
      · rintro ⟨x, ⟨hd, hx⟩, rfl⟩
        exact ⟨baker x, hx, by rw [baker_val, hd]; simp⟩
      · rintro ⟨y, hy, hyr⟩
        have hyr' : (y : ℝ) = 2 * r - 1 := hyr
        have h0 : 1 / 2 ≤ r := by have := y.2.1; linarith
        have h1 : r ≤ 1 := by have := y.2.2; linarith
        have hd : digit ⟨r, by linarith, h1⟩ = true := by simpa [digit] using h0
        refine ⟨⟨r, by linarith, h1⟩, ⟨hd, ?_⟩, rfl⟩
        have : baker ⟨r, by linarith, h1⟩ = y := by
          apply Subtype.ext; rw [baker_val, hd, hyr']; simp
        rw [this]; exact hy
    have sh : volume ((fun r : ℝ => r - 1) ⁻¹' (Subtype.val '' A)) = volume (Subtype.val '' A) := by
      simpa only [sub_eq_add_neg] using measure_preimage_add_right volume (-1 : ℝ) (Subtype.val '' A)
    rw [e, Real.volume_preimage_mul_left (by norm_num), half, sh]

lemma vol_prefix (n : ℕ) (t : ℕ → Set Bool) :
    volume {x : I | ∀ i < n, bits x i ∈ t i} = ∏ i ∈ Finset.range n, HatClaimB.coin (t i) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    set A : Set I := {x | ∀ i < n, bits x i ∈ t (i + 1)} with hAdef
    have hA : MeasurableSet A := by
      have : A = ⋂ i, ⋂ (_ : i < n), (fun x => bits x i) ⁻¹' t (i + 1) := by ext; simp [A]
      rw [this]
      exact .iInter fun i => .iInter fun _ =>
        ((measurable_pi_apply i).comp measurable_bits) (.of_discrete)
    have hmd (b : Bool) : MeasurableSet {x : I | digit x = b ∧ baker x ∈ A} :=
      (measurable_digit (measurableSet_singleton b)).inter (measurable_baker hA)
    have e : {x : I | ∀ i < n + 1, bits x i ∈ t i} = {x | digit x ∈ t 0 ∧ baker x ∈ A} := by
      ext x
      simp only [mem_ofPred_eq, hAdef]
      constructor
      · exact fun h => ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩
      · rintro ⟨h0, h1⟩ i hi
        cases i with
        | zero => exact h0
        | succ i => exact h1 i (by omega)
    have ihA : volume A = ∏ i ∈ Finset.range n, HatClaimB.coin (t (i + 1)) := ih fun i => t (i + 1)
    rw [e, Finset.prod_range_succ', ← ihA, mul_comm]
    have s : {x : I | digit x ∈ t 0 ∧ baker x ∈ A} =
        {x | digit x = false ∧ baker x ∈ A} ∩ {_x | false ∈ t 0} ∪
          {x | digit x = true ∧ baker x ∈ A} ∩ {_x | true ∈ t 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
      cases digit x <;> simp [and_comm]
    rw [s, measure_union _ ((hmd true).inter (.const _))]
    · by_cases h0 : false ∈ t 0 <;> by_cases h1 : true ∈ t 0 <;>
        simp [h0, h1, HatClaimB.coin, vol_step, add_mul]
    · rw [Set.disjoint_left]
      rintro x ⟨⟨h, -⟩, -⟩ ⟨⟨h', -⟩, -⟩
      rw [h] at h'; exact Bool.noConfusion h'

/-- For `x_0` uniform on [0,1] the digits are independent fair bits: the hats of the game. -/
theorem map_bits : (volume : Measure I).map bits = HatClaimB.hatLaw := by
  classical
  unfold HatClaimB.hatLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_bits (.pi s.countable_toSet fun i _ => ht i)]
  obtain ⟨n, hn⟩ : ∃ n, s ⊆ Finset.range n := s.exists_nat_subset_range
  have h := vol_prefix n fun i => if i ∈ s then t i else univ
  have e : {x : I | ∀ i < n, bits x i ∈ if i ∈ s then t i else univ} =
      bits ⁻¹' (s : Set ℕ).pi t := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, Finset.mem_coe]
    refine ⟨fun h i hi => by simpa [hi] using h i (Finset.mem_range.1 (hn hi)), fun h i _ => ?_⟩
    split_ifs with hi
    · exact h i hi
    · trivial
  rw [← e, h, ← Finset.prod_subset hn fun i _ hi => by rw [ite_eq_right hi]; exact measure_univ]
  exact Finset.prod_congr rfl fun i hi => by simp [hi]

/-! ## The one-half bound for the printed game -/

lemma measurableEmbedding_bits : MeasurableEmbedding bits :=
  measurable_bits.measurableEmbedding bits_injective

/-- A measurable left inverse of `bits`. -/
noncomputable def real : (ℕ → Bool) → I := measurableEmbedding_bits.invFun

lemma measurable_real : Measurable real := measurableEmbedding_bits.measurable_invFun

lemma real_bits (x : I) : real (bits x) = x := measurableEmbedding_bits.leftInverse_invFun x

lemma measurableSet_half :
    MeasurableSet {p : I × (ℕ → Bool) | Tendsto (share p.1 p.2) atTop (𝓝 (1 / 2))} := by
  have h := HatClaimB.measurableSet_share_tendsto (1 / 2)
  have hm : Measurable fun p : I × (ℕ → Bool) => (bits p.1, p.2) :=
    (measurable_bits.comp measurable_fst).prodMk measurable_snd
  have e : {p : I × (ℕ → Bool) | Tendsto (share p.1 p.2) atTop (𝓝 (1 / 2))} =
      (fun p : I × (ℕ → Bool) => (bits p.1, p.2)) ⁻¹'
        {p | Tendsto (fun n => HatClaimB.share n p) atTop (𝓝 (1 / 2))} := by
    ext p
    change Tendsto (fun n => share p.1 p.2 n) _ _ ↔ _
    simp only [share_eq]; rfl
  rw [e]; exact hm h

lemma coin_zero (x0 : I) (f : Bool → ℕ → Bool)
    (h : ∀ r, ¬ Tendsto (share x0 (f r)) atTop (𝓝 (1 / 2))) :
    HatClaimB.coin.map f {a | Tendsto (share x0 a) atTop (𝓝 (1 / 2))} = 0 := by
  have hs : MeasurableSet {a | Tendsto (share x0 a) atTop (𝓝 (1 / 2))} :=
    measurable_prodMk_left (x := x0) measurableSet_half
  rw [HatClaimB.coin_map_apply _ hs, Set.indicator_of_notMem (h _), Set.indicator_of_notMem (h _)]
  simp

/-- **The one-half bound for the printed game**, from pair no-signalling, for Markov kernels from
joint inputs in [0,1] to joint outputs. -/
theorem pair_share_half (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] (h : PairNS κ) :
    ∀ᵐ p ∂((volume : Measure I) ⊗ₘ κ.comap told measurable_told),
      Tendsto (share p.1 p.2) atTop (𝓝 (1 / 2)) := by
  have hr : Measurable fun (y : HatPair.JointInput) (j : ℕ) => real (y j) :=
    Measurable.of_eval fun j => measurable_real.comp (measurable_pi_apply j)
  let κ' : Kernel HatPair.JointInput HatPair.Output := κ.comap _ hr
  have hp : HatPair.PairNS κ' := fun j k y y' hj hk =>
    h j k _ _ (congrArg real hj) (congrArg real hk)
  have h1 := Measure.ae_ae_of_ae_compProd (HatPair.share_tendsto_half_of_pairNS κ' hp)
  have h2 : HatPair.hatLaw = (volume : Measure I).map bits := map_bits.symm
  rw [h2] at h1
  refine Measure.ae_compProd_of_ae_ae measurableSet_half ?_
  filter_upwards [ae_of_ae_map measurable_bits.aemeasurable h1] with x0 hx
  have e : (κ'.comap HatPair.gameInput HatPair.measurable_gameInput) (bits x0) =
      (κ.comap told measurable_told) x0 := by
    change κ (fun j => real (HatClaimB.gameInput (bits x0) j)) = κ (told x0)
    rw [← bits_told]; simp only [real_bits]
  rw [e] at hx
  filter_upwards [hx] with a ha
  change Tendsto (fun n => share x0 a n) _ _
  simp only [share_eq]
  simpa [HatPair.share, HatPair.win, HatClaimB.share, HatClaimB.Wins] using ha

theorem MultiPartyNS.pair {e : (ℕ → I) → Measure (ℕ → Bool)} (h : MultiPartyNS e) : PairNS e :=
  fun _ _ y y' hj hk => HatClaimB.pair_eq_of_restrict_eq (S := {i | y i = y' i}) hj hk (h y y')

/-- **The same under Eq. (2.1).** -/
theorem multi_share_half (κ : Kernel (ℕ → I) (ℕ → Bool)) [IsMarkovKernel κ] (h : MultiPartyNS κ) :
    ∀ᵐ p ∂((volume : Measure I) ⊗ₘ κ.comap told measurable_told),
      Tendsto (share p.1 p.2) atTop (𝓝 (1 / 2)) :=
  pair_share_half κ h.pair

/-! ## The one-party condition is not enough -/

lemma measurable_allBits : Measurable fun (y : ℕ → I) (j : ℕ) => bits (y j) :=
  Measurable.of_eval fun j => measurable_bits.comp (measurable_pi_apply j)

lemma response_not_half (x : ℕ → Bool) (b : Bool) : ¬ Tendsto (fun n => HatClaimB.share n
    (x, HatClaimB.response b (HatClaimB.gameInput x))) atTop (𝓝 (1 / 2)) := by
  intro ht
  by_cases hb : x 1 = b
  · have := tendsto_nhds_unique ht (HatClaimB.share_tendsto_one ((HatClaimB.all_win_iff x b).2 hb))
    norm_num at this
  · have hb' : x 1 = !b := by revert hb; cases x 1 <;> cases b <;> decide
    have := tendsto_nhds_unique ht
      (HatClaimB.share_tendsto_zero ((HatClaimB.all_lose_iff x b).2 hb'))
    norm_num at this

/-- **One party is not enough, for the printed game.** The kernel is `HatClaimB.model`
read through the digits: `r` a fair bit, `a_0 = r`, and for `k ≥ 1`
`a_k = r + (first digit of player 0's input) + (first digit of player k-1's input)` mod 2. -/
theorem oneParty_not_enough : ∃ κ : Kernel (ℕ → I) (ℕ → Bool), IsMarkovKernel κ ∧ OnePartyNS κ ∧
    (∀ y k b, κ y {a | a k = b} = 1 / 2) ∧
    (∀ x0, κ (told x0) {a | Tendsto (share x0 a) atTop (𝓝 (1 / 2))} = 0) ∧
    ¬ ∀ᵐ p ∂((volume : Measure I) ⊗ₘ κ.comap told measurable_told),
      Tendsto (share p.1 p.2) atTop (𝓝 (1 / 2)) := by
  let κ : Kernel (ℕ → I) (ℕ → Bool) := HatClaimB.model.comap _ measurable_allBits
  have hm : IsMarkovKernel κ := by unfold κ; infer_instance
  have marg (y : ℕ → I) (k : ℕ) : (κ y).map (fun a => a k) = HatClaimB.coin :=
    HatClaimB.model_marginal _ k
  have h0 (x0 : I) : κ (told x0) {a | Tendsto (share x0 a) atTop (𝓝 (1 / 2))} = 0 := by
    change HatClaimB.model (fun j => bits (told x0 j)) _ = 0
    rw [bits_told, HatClaimB.model_apply]
    refine coin_zero x0 _ fun b hb => response_not_half (bits x0) b ?_
    change Tendsto (fun n => share x0 _ n) _ _ at hb
    simpa only [share_eq] using hb
  refine ⟨κ, hm, fun k y y' _ => by rw [marg, marg], fun y k b => ?_, h0, fun h => ?_⟩
  · have h2 : (κ y).map (fun a => a k) {b} = HatClaimB.coin {b} := by rw [marg]
    have hk : Measurable fun a : ℕ → Bool => a k := measurable_pi_apply k
    rw [Measure.map_apply hk (measurableSet_singleton b)] at h2
    refine Eq.trans h2 ?_
    cases b <;> simp [HatClaimB.coin]
  · obtain ⟨x0, hx⟩ := (Measure.ae_ae_of_ae_compProd h).exists
    have h1 : ∀ᵐ a ∂κ (told x0), ¬ Tendsto (share x0 a) atTop (𝓝 (1 / 2)) := by
      simpa [ae_iff] using h0 x0
    have hx' : ∀ᵐ a ∂κ (told x0), Tendsto (share x0 a) atTop (𝓝 (1 / 2)) := hx
    obtain ⟨a, h2, h3⟩ := (hx'.and h1).exists
    exact h3 h2

/-! ## Measurability cannot be dropped, nor asked of single outputs only -/

/-- A family on bit inputs, read through the digits. -/
noncomputable def pull (e : (ℕ → ℕ → Bool) → Measure (ℕ → Bool)) (y : ℕ → I) : Measure (ℕ → Bool) :=
  e fun j => bits (y j)

lemma pull_multi {e : HatGame.Model} (h : e.NoSignalling) : MultiPartyNS (pull e.law) := by
  intro y y'
  have hs : {j | y j = y' j} = {j | bits (y j) = bits (y' j)} := by
    ext j; exact bits_injective.eq_iff.symm
  rw [hs]; exact h _ _

lemma choice_wins {g : HatGame.Seq → HatGame.Seq} (hg : HatChoice.IsChoice g) (x0 : I) :
    {j | ¬ Correct x0 (HatChoice.ioMap g fun j => bits (told x0 j)) j}.Finite := by
  simp only [correct_iff, bits_told]
  exact HatChoice.finite_losers hg (bits x0)

lemma tendsto_one {x0 : I} {a : ℕ → Bool} (h : {j | ¬ Correct x0 a j}.Finite) :
    Tendsto (share x0 a) atTop (𝓝 1) := by
  simp only [correct_iff] at h
  have h1 := HatInclusion.share_tendsto_one (x := bits x0) (a := a) h
  change Tendsto (fun n => share x0 a n) _ _
  simpa only [share_eq, HatBridge.share_eq] using h1

/-- **Measurability cannot be dropped, for the printed game.** The family is the point mass at the
axiom-of-choice strategy, read through the digits. -/
theorem family_fails : ∃ e : (ℕ → I) → Measure (ℕ → Bool), (∀ y, IsProbabilityMeasure (e y)) ∧
    MultiPartyNS e ∧ (∀ x0, ∀ᵐ a ∂e (told x0), {j | ¬ Correct x0 a j}.Finite) ∧
    (∀ x0, e (told x0) {a | Tendsto (share x0 a) atTop (𝓝 (1 / 2))} = 0) ∧ ¬ Measurable e := by
  obtain ⟨g, hg, -⟩ := HatChoice.exists_isChoice fun _ => false
  let e := pull (HatInclusion.choiceModel g).law
  have hp : ∀ y, IsProbabilityMeasure (e y) := fun y => (HatInclusion.choiceModel g).prob _
  have hns : MultiPartyNS e := pull_multi (HatInclusion.choiceModel_noSignalling g)
  have hw : ∀ x0, ∀ᵐ a ∂e (told x0), {j | ¬ Correct x0 a j}.Finite := by
    intro x0
    change ∀ᵐ a ∂Measure.dirac (HatChoice.ioMap g fun j => bits (told x0 j)), _
    rw [ae_dirac_eq]
    exact choice_wins hg x0
  have h0 : ∀ x0, ∀ᵐ a ∂e (told x0), ¬ Tendsto (share x0 a) atTop (𝓝 (1 / 2)) := by
    intro x0
    filter_upwards [hw x0] with a ha hb
    have := tendsto_nhds_unique (tendsto_one ha) hb
    norm_num at this
  refine ⟨e, hp, hns, hw, fun x0 => by simpa [ae_iff] using h0 x0, fun hm => ?_⟩
  let κ : Kernel (ℕ → I) (ℕ → Bool) := ⟨e, hm⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  obtain ⟨x0, hx⟩ := (Measure.ae_ae_of_ae_compProd (multi_share_half κ hns)).exists
  have hx' : ∀ᵐ a ∂e (told x0), Tendsto (share x0 a) atTop (𝓝 (1 / 2)) := hx
  obtain ⟨a, h1, h2⟩ := (hx'.and (h0 x0)).exists
  exact h2 h1

/-- **Measurability of the single outputs is not enough.** One shared fair bit `r` flips the whole
choice strategy. The law of each single output is constant in the joint input, so it is a Markov
kernel. The measurability in the bounds above is that of the joint law. -/
theorem single_output_measurability_not_enough : ∃ e : (ℕ → I) → Measure (ℕ → Bool),
    (∀ y, IsProbabilityMeasure (e y)) ∧ MultiPartyNS e ∧
    (∀ y k b, e y {a | a k = b} = 1 / 2) ∧
    (∀ x0, e (told x0) {a | Tendsto (share x0 a) atTop (𝓝 (1 / 2))} = 0) := by
  obtain ⟨g, hg, -⟩ := HatChoice.exists_isChoice fun _ => false
  let f (r : Bool) (y : ℕ → I) : ℕ → Bool :=
    fun k => xor r (HatChoice.ioMap g (fun j => bits (y j)) k)
  let e : (ℕ → I) → Measure (ℕ → Bool) := fun y => HatClaimB.coin.map fun r => f r y
  refine ⟨e, fun y => (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable _).aemeasurable).2 inferInstance, fun y y' => ?_, fun y k b => ?_,
    fun x0 => ?_⟩
  · have hr := HatClaimB.measurable_restrict {j | y j = y' j}
    simp only [e]
    rw [Measure.map_map hr (measurable_of_countable _),
      Measure.map_map hr (measurable_of_countable _)]
    congr 1
    funext r j
    have hj : y j.1 = y' j.1 := j.2
    simp only [f, HatChoice.ioMap, Function.comp_apply, Set.domRestrict_apply, hj]
  · have hs : MeasurableSet {a : ℕ → Bool | a k = b} :=
      (show Measurable fun a : ℕ → Bool => a k from measurable_pi_apply k)
        (measurableSet_singleton b)
    simp only [e]
    rw [HatClaimB.coin_map_apply _ hs]
    cases h : HatChoice.ioMap g (fun j => bits (y j)) k <;> cases b <;>
      simp [f, h, Set.indicator]
  · have h1 := tendsto_one (choice_wins hg x0)
    refine coin_zero x0 _ fun r ht' => ?_
    cases r
    · have hf : f false (told x0) = HatChoice.ioMap g fun j => bits (told x0 j) := by
        funext k; simp [f]
      rw [hf] at ht'
      have := tendsto_nhds_unique h1 ht'
      norm_num at this
    · have h2 : Tendsto (fun n : ℕ => 1 - share x0
          (HatChoice.ioMap g fun j => bits (told x0 j)) n) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub h1
      have h3 := tendsto_nhds_unique (h2.congr' ?_) ht'
      · norm_num at h3
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (n : ℝ) ≠ 0 := by positivity
        classical
        have hc := Finset.card_filter_add_card_filter_not (s := Finset.range n)
          fun j => HatChoice.ioMap g (fun j => bits (told x0 j)) j = bits x0 j
        rw [Finset.card_range] at hc
        have hneg : ∀ j, f true (told x0) j = bits x0 j ↔
            ¬ HatChoice.ioMap g (fun j => bits (told x0 j)) j = bits x0 j := by
          intro j
          simp only [f]
          cases HatChoice.ioMap g (fun j => bits (told x0 j)) j <;> cases bits x0 j <;> decide
        have hc' : (n : ℝ) = _ := (congrArg (Nat.cast (R := ℝ)) hc).symm
        rw [Nat.cast_add] at hc'
        rw [share_eq, share_eq]
        simp only [HatClaimB.share, HatClaimB.Wins, hneg, Finset.sum_boole]
        rw [eq_div_iff hn', sub_mul, div_mul_cancel₀ _ hn', one_mul, sub_eq_iff_eq_add']
        exact hc'

/-! ## Witnesses -/

theorem pair_share_half_nonvacuous :
    ∃ κ : Kernel (ℕ → I) (ℕ → Bool), IsMarkovKernel κ ∧ PairNS κ ∧ MultiPartyNS κ := by
  have h : MultiPartyNS (Kernel.const (ℕ → I) HatClaimB.hatLaw) := fun y y' => by
    simp only [Kernel.const_apply]
  exact ⟨_, inferInstance, h.pair, h⟩

/-- A known case: with independent fair guesses the share of winners tends to 1/2. -/
theorem multi_share_half_instance :
    ∀ᵐ p ∂((volume : Measure I) ⊗ₘ
        (Kernel.const (ℕ → I) HatClaimB.hatLaw).comap told measurable_told),
      Tendsto (share p.1 p.2) atTop (𝓝 (1 / 2)) :=
  multi_share_half _ fun y y' => by simp only [Kernel.const_apply]

end R8.H8E.UnitInterval

#print axioms R8.H8E.UnitInterval.map_bits
#print axioms R8.H8E.UnitInterval.pair_share_half
#print axioms R8.H8E.UnitInterval.multi_share_half
#print axioms R8.H8E.UnitInterval.oneParty_not_enough
#print axioms R8.H8E.UnitInterval.family_fails
#print axioms R8.H8E.UnitInterval.single_output_measurability_not_enough
#print axioms R8.H8E.UnitInterval.pair_share_half_nonvacuous
#print axioms R8.H8E.UnitInterval.multi_share_half_instance
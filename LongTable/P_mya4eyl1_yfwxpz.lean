import LongTable.P_mya4bbqe_iboo3v
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# The best mean of any score of the win pattern is a finite linear programme with no gap

For a finite set of players, every sight relation and every function `f` of the pattern of winners:
the largest mean of `f` over all no-signalling models exists, and it equals the smallest `c` such
that `f ≤ c + ∑ S, y S * (product of the ±1 scores over S)` everywhere, where `y S` may be non-zero
only for sets `S` in which some member is seen by no member.

`sees j i` says that player `j` sees hat `i`. The definitions are written out below; they agree with
those of `R6.H6L.LinSym` (#mya4bbqe-iboo3v), which gives the description of the win laws.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace R6.H6L.LinDual

variable {V : Type*}

/-- Every member of `S` is seen by some member of `S`. -/
def SelfSeen (sees : V → V → Prop) (S : Finset V) : Prop := ∀ i ∈ S, ∃ j ∈ S, sees j i

/-- The product over `S` of the scores, `1` for a win (`true`) and `-1` for a loss. -/
def chi (S : Finset V) (w : V → Bool) : ℝ := ∏ i ∈ S, if w i then 1 else -1

/-- A fair coin. -/
noncomputable def fair : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- `μ` is the law of the pattern of winners of some no-signalling model for `sees`: hats are
independent fair coins, the joint guess is drawn from the Markov kernel `κ`, and for every finite
set `F` the law of the guesses of `F` depends only on the hats seen by members of `F`. -/
def IsWinLaw (sees : V → V → Prop) (μ : Measure (V → Bool)) : Prop :=
  ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧
    (∀ (F : Finset V) (x y : V → Bool), (∀ j ∈ F, ∀ i, sees j i → x i = y i) → ∀ c : V → Bool,
      κ x {g | ∀ k ∈ F, g k = c k} = κ y {g | ∀ k ∈ F, g k = c k}) ∧
    ((Measure.infinitePi fun _ : V => fair) ⊗ₘ κ).map (fun p j => decide (p.2 j = p.1 j)) = μ

lemma isWinLaw_iff (sees : V → V → Prop) (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] :
    IsWinLaw sees μ ↔ ∀ S : Finset V, ¬ SelfSeen sees S → ∫ w, chi S w ∂μ = 0 :=
  (R6.H6L.LinSym.isWinLaw_iff sees μ).trans (R6.H6L.LinSym.symm_iff_moments sees μ)

lemma prob_of_isWinLaw (sees : V → V → Prop) (μ : Measure (V → Bool)) (h : IsWinLaw sees μ) :
    IsProbabilityMeasure μ := by
  obtain ⟨κ, hκ, _, rfl⟩ := h
  have : IsProbabilityMeasure fair := by
    constructor
    simp [fair, ENNReal.inv_two_add_inv_two]
  have m : Measurable fun p : (V → Bool) × (V → Bool) => fun j => decide (p.2 j = p.1 j) := by
    refine Measurable.of_eval fun j => ?_
    have h : Measurable fun p : (V → Bool) × (V → Bool) => (p.1 j, p.2 j) := by fun_prop
    exact (measurable_of_countable (fun q : Bool × Bool => decide (q.2 = q.1))).comp h
  constructor
  rw [Measure.map_apply m MeasurableSet.univ, Set.preimage_univ, measure_univ]

variable [Fintype V]

/-- The largest value of a function on patterns. -/
noncomputable def top (h : (V → Bool) → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty h

lemma le_top' (h : (V → Bool) → ℝ) (w) : h w ≤ top h := Finset.le_sup' h (Finset.mem_univ w)

lemma top_le {h : (V → Bool) → ℝ} {a : ℝ} (ha : ∀ w, h w ≤ a) : top h ≤ a :=
  Finset.sup'_le _ _ fun w _ => ha w

lemma sum_chi (S : Finset V) (hS : S.Nonempty) : ∑ w : V → Bool, chi S w = 0 := by
  obtain ⟨i, hi⟩ := hS
  have inv : Function.Involutive fun w : V → Bool => Function.update w i (!w i) := by
    intro w
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have e := Equiv.sum_comp (inv.toPerm _) (chi S)
  have f : ∀ w : V → Bool, chi S (Function.update w i (!w i)) = - chi S w := by
    intro w
    have := R6.H6L.LinSym.chi_flip S i w
    rwa [ite_eq_left hi] at this
  simp only [Function.Involutive.coe_toPerm, f, Finset.sum_neg_distrib] at e
  linarith

/-- The functions `∑ S, y S * chi S` with `y` zero on self-seen sets. -/
noncomputable def W (sees : V → V → Prop) : Submodule ℝ ((V → Bool) → ℝ) :=
  Submodule.map (Fintype.linearCombination ℝ (chi (V := V)))
    { carrier := {y | ∀ S, SelfSeen sees S → y S = 0}
      add_mem' := fun ha hb S hS => by simp [ha S hS, hb S hS]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c y hy S hS => by simp [hy S hS] }

lemma mem_W {sees : V → V → Prop} {g : (V → Bool) → ℝ} :
    g ∈ W sees ↔ ∃ y : Finset V → ℝ, (∀ S, SelfSeen sees S → y S = 0) ∧
      ∀ w, g w = ∑ S, y S * chi S w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, fun w => by simp [Fintype.linearCombination_apply]⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by funext w; simp [Fintype.linearCombination_apply, h w]⟩

lemma sum_W {sees : V → V → Prop} {g : (V → Bool) → ℝ} (hg : g ∈ W sees) : ∑ w, g w = 0 := by
  obtain ⟨y, hy, h⟩ := mem_W.1 hg
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [← Finset.mul_sum]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [hy ∅ (by simp [SelfSeen]), zero_mul]
  · rw [sum_chi S hS, mul_zero]

/-- The value of the dual programme. -/
noncomputable def pval (sees : V → V → Prop) (h : (V → Bool) → ℝ) : ℝ :=
  sInf ((fun g => top (h - g)) '' (W sees : Set ((V → Bool) → ℝ)))

lemma bdd (sees : V → V → Prop) (h : (V → Bool) → ℝ) :
    BddBelow ((fun g => top (h - g)) '' (W sees : Set ((V → Bool) → ℝ))) := by
  refine ⟨(∑ w, h w) / Fintype.card (V → Bool), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have c : (0:ℝ) < Fintype.card (V → Bool) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ c]
  have := Finset.sum_le_sum (s := Finset.univ) fun w _ => le_top' (h - g) w
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_W hg, sub_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at this
  rw [mul_comm]; exact this

lemma pval_le (sees : V → V → Prop) (h g : (V → Bool) → ℝ) (hg : g ∈ W sees) :
    pval sees h ≤ top (h - g) := csInf_le (bdd sees h) ⟨g, hg, rfl⟩

lemma le_pval (sees : V → V → Prop) (h : (V → Bool) → ℝ) (a : ℝ)
    (ha : ∀ g ∈ W sees, a ≤ top (h - g)) : a ≤ pval sees h := by
  refine le_csInf ⟨_, 0, (W sees).zero_mem, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ha g hg

lemma pval_smul_le (sees : V → V → Prop) (c : ℝ) (hc : 0 < c) (h : (V → Bool) → ℝ) :
    pval sees (c • h) ≤ c * pval sees h := by
  rw [← div_le_iff₀' hc]
  refine le_pval sees h _ fun g hg => ?_
  rw [div_le_iff₀' hc]
  refine (pval_le sees _ _ ((W sees).smul_mem c hg)).trans (top_le fun w => ?_)
  have := mul_le_mul_of_nonneg_left (le_top' (h - g) w) hc.le
  simpa [mul_sub] using this

lemma pval_smul (sees : V → V → Prop) (c : ℝ) (hc : 0 < c) (h : (V → Bool) → ℝ) :
    pval sees (c • h) = c * pval sees h := by
  refine le_antisymm (pval_smul_le sees c hc h) ?_
  have := pval_smul_le sees c⁻¹ (inv_pos.2 hc) (c • h)
  rw [inv_smul_smul₀ hc.ne', le_inv_mul_iff₀ hc] at this
  exact this

lemma pval_add (sees : V → V → Prop) (h k : (V → Bool) → ℝ) :
    pval sees (h + k) ≤ pval sees h + pval sees k := by
  rw [← sub_le_iff_le_add]
  refine le_pval sees h _ fun g hg => ?_
  rw [sub_le_comm]
  refine le_pval sees k _ fun g' hg' => ?_
  rw [sub_le_iff_le_add']
  refine (pval_le sees _ _ ((W sees).add_mem hg hg')).trans (top_le fun w => ?_)
  have h1 := le_top' (h - g) w
  have h2 := le_top' (k - g') w
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
  linarith

lemma pval_zero (sees : V → V → Prop) : pval sees (0 : (V → Bool) → ℝ) = 0 := by
  have := pval_smul sees 2 two_pos (0 : (V → Bool) → ℝ)
  rw [smul_zero] at this
  linarith

/-- The dual programme attains its value. -/
lemma attained (sees : V → V → Prop) (f : (V → Bool) → ℝ) :
    ∃ g ∈ W sees, top (f - g) = pval sees f := by
  have ct : Continuous fun g : (V → Bool) → ℝ => top (f - g) := by
    unfold top
    exact Continuous.finset_sup'_apply _ fun w _ => by
      simp only [Pi.sub_apply]; fun_prop
  set K : Set ((V → Bool) → ℝ) :=
    (W sees : Set ((V → Bool) → ℝ)) ∩ {g | top (f - g) ≤ pval sees f + 1} with hK
  have ne : K.Nonempty := by
    obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (s := (fun g => top (f - g)) '' (W sees : Set ((V → Bool) → ℝ)))
      ⟨_, 0, (W sees).zero_mem, rfl⟩ (lt_add_one (pval sees f))
    exact ⟨g, hg, hlt.le⟩
  have cl : IsClosed K :=
    (W sees).closed_of_finiteDimensional.inter (isClosed_le ct continuous_const)
  let B : ℝ := ∑ w, |f w - (pval sees f + 1)|
  have sub : K ⊆ Metric.closedBall 0 B := by
    rintro g ⟨hg, hb⟩
    have low : ∀ v, -|f v - (pval sees f + 1)| ≤ g v := by
      intro v
      have h1 := (le_top' (f - g) v).trans hb
      have h2 := neg_abs_le (f v - (pval sees f + 1))
      simp only [Pi.sub_apply] at h1
      linarith
    have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg B0]
    intro w
    have part : ∀ s : Finset (V → Bool), ∑ v ∈ s, |f v - (pval sees f + 1)| ≤ B := fun s =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => abs_nonneg _
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := part {w}
      rw [Finset.sum_singleton] at this
      linarith [low w]
    · have s0 := sum_W hg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at s0
      have := Finset.sum_le_sum (s := Finset.univ.erase w) fun v _ => low v
      rw [Finset.sum_neg_distrib] at this
      linarith [part (Finset.univ.erase w)]
  have cp : IsCompact K := (isCompact_closedBall 0 B).of_isClosed_subset cl sub
  obtain ⟨g, hg, hmin⟩ := cp.exists_isMinOn ne ct.continuousOn
  refine ⟨g, hg.1, le_antisymm (le_pval sees f _ fun g' hg' => ?_) (pval_le sees f g hg.1)⟩
  by_cases h : top (f - g') ≤ pval sees f + 1
  · exact hmin ⟨hg', h⟩
  · exact hg.2.trans (not_le.1 h).le

/-- The primal value is reached: a probability law killing `W` with mean of `f` equal to the dual
value (Hahn-Banach). -/
lemma primal (sees : V → V → Prop) (f : (V → Bool) → ℝ) :
    ∃ μ : Measure (V → Bool), IsProbabilityMeasure μ ∧ IsWinLaw sees μ ∧
      ∫ w, f w ∂μ = pval sees f := by
  have H : ∀ c : ℝ, c • f = 0 → c • pval sees f = 0 := by
    intro c hc
    rcases smul_eq_zero.1 hc with h | h
    · simp [h]
    · rw [h, pval_zero, smul_zero]
  have dom : ∀ x : (LinearPMap.mkSpanSingleton' (R := ℝ) (σ := RingHom.id ℝ) f (pval sees f)
      H).domain, (LinearPMap.mkSpanSingleton' (R := ℝ) (σ := RingHom.id ℝ) f (pval sees f) H) x
      ≤ pval sees (x : (V → Bool) → ℝ) := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h1 := pval_add sees (c • f) ((-c) • f)
      rw [← add_smul, add_neg_cancel, zero_smul, pval_zero,
        pval_smul sees (-c) (neg_pos.2 hc)] at h1
      linarith
    · simp [pval_zero]
    · rw [pval_smul sees c hc]
  obtain ⟨L, hL, hle⟩ := exists_extension_of_le_sublinear _ (pval sees)
    (fun c hc x => pval_smul sees c hc x) (fun x y => pval_add sees x y) dom
  have Lf : L f = pval sees f := by
    have := hL ⟨f, Submodule.mem_span_singleton_self f⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
  have Ltop : ∀ h : (V → Bool) → ℝ, L h ≤ top h := fun h =>
    (hle h).trans (by simpa using pval_le sees h 0 (W sees).zero_mem)
  have LW : ∀ g ∈ W sees, L g = 0 := by
    have key : ∀ g ∈ W sees, L g ≤ 0 := fun g hg =>
      (hle g).trans ((pval_le sees g g hg).trans (top_le fun w => by simp))
    intro g hg
    have h2 := key (-g) ((W sees).neg_mem hg)
    rw [map_neg] at h2
    linarith [key g hg]
  let δ : (V → Bool) → (V → Bool) → ℝ := fun w => Pi.single w 1
  let p : (V → Bool) → ℝ := fun w => L (δ w)
  have p0 : ∀ w, 0 ≤ p w := by
    intro w
    have h1 : L (-δ w) ≤ 0 := (Ltop _).trans (top_le fun v => by
      by_cases hv : v = w <;> simp [δ, hv])
    rw [map_neg] at h1
    simp only [p]
    linarith
  have repr : ∀ h : (V → Bool) → ℝ, ∑ w, p w * h w = L h := by
    intro h
    conv_rhs => rw [pi_eq_sum_univ' h]
    rw [map_sum]
    exact Finset.sum_congr rfl fun w _ => by
      rw [map_smul, smul_eq_mul, mul_comm]
  have p1 : ∑ w, p w = 1 := by
    have h1 := repr 1
    simp only [Pi.one_apply, mul_one] at h1
    rw [h1]
    have a : L 1 ≤ 1 := (Ltop _).trans (top_le fun _ => le_rfl)
    have b : L (-1) ≤ -1 := (Ltop _).trans (top_le fun _ => le_rfl)
    rw [map_neg] at b
    linarith
  let μ : Measure (V → Bool) := ∑ w, ENNReal.ofReal (p w) • Measure.dirac w
  have prob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => p0 w, p1, ENNReal.ofReal_one]
  have integ : ∀ h : (V → Bool) → ℝ, ∫ w, h w ∂μ = L h := by
    intro h
    rw [← repr h]
    simp only [μ]
    rw [integral_finsetSum_measure fun w _ =>
      (Integrable.of_finite (f := h)).smul_measure ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun w _ => by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (p0 w), smul_eq_mul]
  refine ⟨μ, prob, ?_, (integ f).trans Lf⟩
  rw [isWinLaw_iff]
  intro S hS
  rw [integ]
  refine LW _ (mem_W.2 ⟨Pi.single S 1, fun T hT => ?_, fun w => ?_⟩)
  · exact Pi.single_eq_of_ne (fun h : T = S => hS (h ▸ hT)) _
  · rw [Finset.sum_eq_single S (fun T _ hT => by rw [Pi.single_eq_of_ne hT, zero_mul])
      (fun h => absurd (Finset.mem_univ S) h), Pi.single_eq_same, one_mul]

/-- **No duality gap, and both optima are attained.** For finitely many players, any sight relation
and any `f` on win patterns, one number `m` is both the largest mean of `f` over all no-signalling
models and the smallest `c` with `f ≤ c + ∑ S, y S * chi S` for some `y` vanishing on the self-seen
sets. -/
theorem max_mean_eq_min_bound (sees : V → V → Prop) (f : (V → Bool) → ℝ) :
    ∃ m : ℝ,
      IsGreatest {r | ∃ μ : Measure (V → Bool), IsWinLaw sees μ ∧ r = ∫ w, f w ∂μ} m ∧
      IsLeast {c | ∃ y : Finset V → ℝ, (∀ S, SelfSeen sees S → y S = 0) ∧
        ∀ w, f w ≤ c + ∑ S, y S * chi S w} m := by
  obtain ⟨μ, hμ, hw, hv⟩ := primal sees f
  obtain ⟨g, hg, ht⟩ := attained sees f
  obtain ⟨y, hy, hgy⟩ := mem_W.1 hg
  have weak : ∀ (ν : Measure (V → Bool)), IsWinLaw sees ν → ∀ (c : ℝ) (z : Finset V → ℝ),
      (∀ S, SelfSeen sees S → z S = 0) → (∀ w, f w ≤ c + ∑ S, z S * chi S w) →
      ∫ w, f w ∂ν ≤ c := by
    intro ν hν c z hz hb
    have := prob_of_isWinLaw sees ν hν
    refine (integral_mono (Integrable.of_finite) (Integrable.of_finite) hb).trans (le_of_eq ?_)
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
      integral_finsetSum _ fun _ _ => Integrable.of_finite]
    have : ∑ S, ∫ w, z S * chi S w ∂ν = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [integral_const_mul]
      by_cases hS : SelfSeen sees S
      · rw [hz S hS, zero_mul]
      · rw [(isWinLaw_iff sees ν).1 hν S hS, mul_zero]
    rw [this]
    simp
  refine ⟨pval sees f, ⟨⟨μ, hw, hv.symm⟩, ?_⟩, ⟨y, hy, fun w => ?_⟩, ?_⟩
  · rintro _ ⟨ν, hν, rfl⟩
    obtain ⟨z, hz, hgz⟩ := mem_W.1 hg
    refine weak ν hν _ z hz fun w => ?_
    have := (le_top' (f - g) w)
    rw [ht, Pi.sub_apply, hgz w] at this
    linarith
  · have := (le_top' (f - g) w)
    rw [ht, Pi.sub_apply, hgy w] at this
    linarith
  · rintro c ⟨z, hz, hb⟩
    rw [← hv]
    exact weak μ hw c z hz hb

end R6.H6L.LinDual

#print axioms R6.H6L.LinDual.max_mean_eq_min_bound
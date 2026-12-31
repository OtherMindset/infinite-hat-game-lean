import LongTable.P_mya316qc_uififi

/-!
# Reader's form: everybody wins with probability 1/4 exactly for 3-colourable graphs

The statements below use only finite sums. All definitions they rest on are written out in this
file. The import is needed for the proofs only.

A *table* `q` gives, for each colouring `x` of the players' hats, probabilities `q x g` for the
joint guess `g`. It is no-signalling for `sees` when the marginal of the guesses of any set `F`
of players depends only on the hats that some member of `F` sees. Hats are independent fair
coins, so the chance that every player guesses its own hat is `(∑ x, q x x) / 2 ^ |players|`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace R6.H6L.AllWinPlain

variable {V : Type*}

/-- `sees G p q`: player `p` sees the hat of player `q`. Player `(v,v,j)` is hidden from every
`(v,w,j+1)`; if `v` and `w` are adjacent, `(v,w,k)` is hidden from `(w,w,k)`; no player sees
itself; everything else is seen. -/
def sees (G : SimpleGraph V) (p q : V × V × Fin 3) : Prop :=
  p ≠ q ∧ ¬ ((q.1 = q.2.1 ∧ p.1 = q.1 ∧ p.2.2 = q.2.2 + 1) ∨
    (G.Adj q.1 q.2.1 ∧ p = (q.2.1, q.2.1, q.2.2)))

section Tables

variable {P : Type*} [Fintype P] (s : P → P → Prop)

/-- A probability table of joint guesses that satisfies no-signalling. -/
def IsNoSig (q : (P → Bool) → (P → Bool) → ℝ) : Prop :=
  (∀ x g, 0 ≤ q x g) ∧ (∀ x, ∑ g, q x g = 1) ∧
    ∀ (F : Finset P) (x y : P → Bool), (∀ j ∈ F, ∀ i, s j i → x i = y i) → ∀ g : P → Bool,
      (∑ h ∈ Finset.univ.filter (fun h => ∀ j ∈ F, h j = g j), q x h)
        = ∑ h ∈ Finset.univ.filter (fun h => ∀ j ∈ F, h j = g j), q y h

/-- The chance that every player guesses its own hat. -/
noncomputable def value (q : (P → Bool) → (P → Bool) → ℝ) : ℝ :=
  (∑ x, q x x) / 2 ^ Fintype.card P

/-- A deterministic strategy: player `j` uses only the hats that it sees. -/
def IsPure (f : (P → Bool) → P → Bool) : Prop :=
  ∀ j x y, (∀ i, s j i → x i = y i) → f x j = f y j

/-! ## The bridge to kernels -/

noncomputable def toKernel (q : (P → Bool) → (P → Bool) → ℝ) : Kernel (P → Bool) (P → Bool) :=
  ⟨fun x => ∑ g, ENNReal.ofReal (q x g) • Measure.dirac g, Measurable.of_discrete⟩

lemma toKernel_real (q : (P → Bool) → (P → Bool) → ℝ) (h0 : ∀ x g, 0 ≤ q x g) (x : P → Bool)
    (S : Finset (P → Bool)) : (toKernel q x).real (↑S) = ∑ h ∈ S, q x h := by
  have e : ∀ h, toKernel q x {h} = ENNReal.ofReal (q x h) := fun h => by
    change (∑ g, ENNReal.ofReal (q x g) • Measure.dirac g : Measure (P → Bool)) {h} = _
    rw [Measure.finsetSum_apply, Finset.sum_eq_single h]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [measureReal_def, ← sum_measure_singleton, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun h _ => by rw [e, ENNReal.toReal_ofReal (h0 _ _)]
  · intro h _; rw [e]; exact ENNReal.ofReal_ne_top

lemma toKernel_markov (q : (P → Bool) → (P → Bool) → ℝ) (h0 : ∀ x g, 0 ≤ q x g)
    (h1 : ∀ x, ∑ g, q x g = 1) : IsMarkovKernel (toKernel q) := by
  refine ⟨fun x => ⟨?_⟩⟩
  have h := toKernel_real q h0 x Finset.univ
  rw [h1, Finset.coe_univ, measureReal_def] at h
  exact (ENNReal.toReal_eq_one_iff _).1 h

lemma restr_preimage (F : Finset P) (g : P → Bool) :
    (F.restrict : (P → Bool) → _) ⁻¹' {F.restrict g}
      = ↑(Finset.univ.filter (fun h : P → Bool => ∀ j ∈ F, h j = g j)) := by
  ext h; simp [funext_iff, Finset.restrict]

lemma noSig_iff (κ : Kernel (P → Bool) (P → Bool)) [IsMarkovKernel κ]
    (q : (P → Bool) → (P → Bool) → ℝ)
    (hq : ∀ x (S : Finset (P → Bool)), (κ x).real (↑S) = ∑ h ∈ S, q x h) :
    R3.H3.NoSig s κ ↔
      ∀ (F : Finset P) (x y : P → Bool), (∀ j ∈ F, ∀ i, s j i → x i = y i) → ∀ g : P → Bool,
        (∑ h ∈ Finset.univ.filter (fun h => ∀ j ∈ F, h j = g j), q x h)
          = ∑ h ∈ Finset.univ.filter (fun h => ∀ j ∈ F, h j = g j), q y h := by
  have m : ∀ (F : Finset P) (x g : P → Bool),
      ((κ x).map F.restrict).real {F.restrict g}
        = ∑ h ∈ Finset.univ.filter (fun h => ∀ j ∈ F, h j = g j), q x h := by
    intro F x g
    rw [map_measureReal_apply (R3.H3.measurable_restr F) (measurableSet_singleton _),
      restr_preimage, hq]
  constructor
  · intro h F x y hxy g
    rw [← m, ← m, h F x y hxy]
  · intro h F x y hxy
    refine Measure.ext_of_singleton fun c => ?_
    let g : P → Bool := fun i => if hi : i ∈ F then c ⟨i, hi⟩ else false
    have hc : F.restrict g = c := by
      funext k; simp [g, Finset.restrict, k.2]
    have := h F x y hxy g
    rw [← m, ← m, hc, measureReal_def, measureReal_def] at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

lemma winLaw_all (κ : Kernel (P → Bool) (P → Bool)) [IsMarkovKernel κ]
    (q : (P → Bool) → (P → Bool) → ℝ)
    (hq : ∀ x (S : Finset (P → Bool)), (κ x).real (↑S) = ∑ h ∈ S, q x h) :
    (R3.H3.winLaw κ).real {w | ∀ p, w p = true} = value q := by
  have hs : ∀ x : P → Bool, (R3.H3.hats P).real {x} = 1 / 2 ^ Fintype.card P := fun x => by
    have e : ({x} : Set (P → Bool)) = R3.H3.pat Finset.univ x := by
      ext w; simp [R3.H3.pat, funext_iff]
    rw [measureReal_def, e, R3.H3.hats_pat, ENNReal.toReal_pow, Finset.card_univ]
    simp
  have hd : ∀ x : P → Bool,
      Prod.mk x ⁻¹' (R3.H3.wins ⁻¹' {w : P → Bool | ∀ p, w p = true}) = {x} := by
    intro x; ext a; simp [R3.H3.wins, funext_iff]
  have mA : MeasurableSet {w : P → Bool | ∀ p, w p = true} := (Set.toFinite _).measurableSet
  have e1 : ∀ x : P → Bool, κ x {x} = ENNReal.ofReal (q x x) := fun x => by
    have := hq x {x}
    rw [Finset.coe_singleton, Finset.sum_singleton, measureReal_def] at this
    rw [← this, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, R3.H3.winLaw, Measure.map_apply R3.H3.measurable_wins mA, R3.H3.play,
    Measure.compProd_apply (R3.H3.measurable_wins mA), lintegral_fintype,
    ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    value, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h0 : 0 ≤ q x x := by
    have := hq x {x}
    rw [Finset.sum_singleton] at this
    rw [← this]; exact measureReal_nonneg
  have h2 := hs x
  rw [measureReal_def] at h2
  rw [ENNReal.toReal_mul, hd, e1, ENNReal.toReal_ofReal h0, h2]
  ring

end Tables

variable [Fintype V] [Nonempty V] (G : SimpleGraph V)

lemma sees_eq : sees G = R6.H6L.AllWin.seesW G := rfl

/-- **Bound.** In every no-signalling table everybody wins with chance at most `1/4`. -/
theorem value_le (q : (V × V × Fin 3 → Bool) → (V × V × Fin 3 → Bool) → ℝ)
    (h : IsNoSig (sees G) q) : value q ≤ 1 / 4 := by
  obtain ⟨h0, h1, h2⟩ := h
  have := toKernel_markov q h0 h1
  have hq := toKernel_real q h0
  rw [← winLaw_all (toKernel q) q hq]
  exact R6.H6L.AllWin.all_win_le_quarter (G := G) (toKernel q)
    ((noSig_iff (sees G) _ q hq).2 h2)

/-- **The value `1/4` is reached iff the graph is 3-colourable.** -/
theorem table_iff_colorable :
    (∃ q : (V × V × Fin 3 → Bool) → (V × V × Fin 3 → Bool) → ℝ,
      IsNoSig (sees G) q ∧ value q = 1 / 4) ↔ G.Colorable 3 := by
  rw [← R6.H6L.AllWin.quarter_iff_colorable (G := G)]
  constructor
  · rintro ⟨q, ⟨h0, h1, h2⟩, hv⟩
    have := toKernel_markov q h0 h1
    have hq := toKernel_real q h0
    exact ⟨toKernel q, this, (noSig_iff (sees G) _ q hq).2 h2,
      (winLaw_all _ q hq).trans hv⟩
  · rintro ⟨κ, _, h, hv⟩
    have hq : ∀ x (S : Finset (V × V × Fin 3 → Bool)),
        (κ x).real (↑S) = ∑ g ∈ S, (κ x).real {g} := fun x S =>
      (sum_measureReal_singleton S).symm
    refine ⟨fun x g => (κ x).real {g}, ⟨fun _ _ => measureReal_nonneg, fun x => ?_,
      (noSig_iff (sees G) κ _ hq).1 h⟩, (winLaw_all κ _ hq).symm.trans hv⟩
    have h := hq x Finset.univ
    rw [Finset.coe_univ, probReal_univ] at h
    convert h.symm

/-- **The same for deterministic strategies.** -/
theorem pure_iff_colorable :
    (∃ f : (V × V × Fin 3 → Bool) → (V × V × Fin 3 → Bool), IsPure (sees G) f ∧
      ((Finset.univ.filter fun x => f x = x).card : ℝ)
        / 2 ^ Fintype.card (V × V × Fin 3) = 1 / 4) ↔ G.Colorable 3 := by
  rw [← R6.H6L.AllWin.strategy_quarter_iff_colorable (G := G)]
  have key : ∀ f : (V × V × Fin 3 → Bool) → (V × V × Fin 3 → Bool),
      (R3.H3.hats (V × V × Fin 3)).real {x | ∀ p, f x p = x p}
        = ((Finset.univ.filter fun x => f x = x).card : ℝ)
          / 2 ^ Fintype.card (V × V × Fin 3) := by
    intro f
    have e : {x | ∀ p, f x p = x p} = ↑(Finset.univ.filter fun x => f x = x) := by
      ext x; simp [funext_iff]
    rw [e, ← sum_measureReal_singleton]
    have hs : ∀ x : V × V × Fin 3 → Bool,
        (R3.H3.hats (V × V × Fin 3)).real {x} = 1 / 2 ^ Fintype.card (V × V × Fin 3) := fun x => by
      have e : ({x} : Set (V × V × Fin 3 → Bool)) = R3.H3.pat Finset.univ x := by
        ext w; simp [R3.H3.pat, funext_iff]
      rw [measureReal_def, e, R3.H3.hats_pat, ENNReal.toReal_pow, Finset.card_univ]
      simp
    rw [Finset.sum_congr rfl fun x _ => hs x, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  constructor
  · rintro ⟨f, hf, hv⟩
    exact ⟨f, ⟨Measurable.of_discrete, hf⟩, (key f).trans hv⟩
  · rintro ⟨f, hf, hv⟩
    exact ⟨f, hf.sight, (key f).symm.trans hv⟩

end R6.H6L.AllWinPlain

#print axioms R6.H6L.AllWinPlain.value_le
#print axioms R6.H6L.AllWinPlain.table_iff_colorable
#print axioms R6.H6L.AllWinPlain.pure_iff_colorable
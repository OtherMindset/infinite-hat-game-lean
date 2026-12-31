import LongTable.P_myap8aa4_jbbwj4
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-!
# What measurable strategies cannot do when infinitely many players see all other hats

* A measurable set of colourings that is (almost) disjoint from its image under the change of hat
  `i`, for infinitely many `i`, is null.
* So measurable strategies, with shared randomness, make all but finitely many players win with
  probability `0`, for any sight relation in which nobody sees their own hat.
* The box of the imported file is therefore not a measurable mixture of strategies. On true
  colourings each finite set of players is such a mixture; on arbitrary reports two players are not.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical symmDiff
open R3.H3 R5.H5.Box R8.H8G.Box

namespace R8.H8G.Classical

variable {V : Type*}

/-! ## The null lemma -/

/-- A measurable set that almost misses its image under the change of hat `i`, for infinitely many
`i`, is null. -/
theorem null_of_flip {W : Set (V → Bool)} (hW : MeasurableSet W) {S : Set V} (hS : S.Infinite)
    (h : ∀ i ∈ S, hats V (W ∩ flip1 i ⁻¹' W) = 0) : hats V W = 0 := by
  by_contra h0
  have hpos : 0 < (hats V).real W := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  obtain ⟨t, ht, hlt⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (hats V)
    isSetAlgebra_measurableCylinders generateFrom_measurableCylinders.symm).approx W hW
      (measure_ne_top _ _) ((hats V).real W / 4) (by linarith)
  obtain ⟨F, T, mT, rfl⟩ := (mem_measurableCylinders t).1 ht
  obtain ⟨i, hiS, hiF⟩ := hS.exists_notMem_finset F
  have mt := MeasurableSet.of_mem_measurableCylinders ht
  have hd : (hats V).real (W ∆ cylinder F T) < (hats V).real W / 4 :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hlt
  have inv : flip1 i ⁻¹' cylinder F T = cylinder F T := by
    ext x
    have : F.restrict (flip1 i x) = F.restrict x := by
      funext k
      have : k.1 ≠ i := fun e => hiF (e ▸ k.2)
      simp [flip1, this]
    simp only [Set.mem_preimage, mem_cylinder, this]
  let A := W ∩ cylinder F T
  have mA : MeasurableSet A := hW.inter mt
  have mf := measurable_flip1 (V := V) i
  have hB : (hats V).real (flip1 i ⁻¹' A) = (hats V).real A := by
    rw [← map_measureReal_apply mf mA, hats_map_flip1]
  have hAB : (hats V).real (A ∩ flip1 i ⁻¹' A) = 0 := by
    rw [measureReal_def, measure_mono_null _ (h i hiS), ENNReal.toReal_zero]
    exact fun x hx => ⟨hx.1.1, hx.2.1⟩
  have hU : (hats V).real (A ∪ flip1 i ⁻¹' A) ≤ (hats V).real (cylinder F T) :=
    measureReal_mono (Set.union_subset Set.inter_subset_right
      (by rw [Set.preimage_inter, inv]; exact Set.inter_subset_right))
  have h1 := measureReal_union_add_inter (μ := hats V) (s := A) (mf mA)
  have h2 : (hats V).real W ≤ (hats V).real A + (hats V).real (W ∆ cylinder F T) := by
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    by_cases hc : x ∈ cylinder F T
    · exact Or.inl ⟨hx, hc⟩
    · exact Or.inr (Or.inl ⟨hx, hc⟩)
  have h3 : (hats V).real (cylinder F T) ≤ (hats V).real W + (hats V).real (W ∆ cylinder F T) := by
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    by_cases hc : x ∈ W
    · exact Or.inl hc
    · exact Or.inr (Or.inr ⟨hx, hc⟩)
  linarith

/-! ## Measurable strategies -/

/-- Infinitely many players of a measurable strategy, none seeing their own hat, all win with
probability `0`. -/
theorem all_win_null {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i) {f : (V → Bool) → V → Bool}
    (hf : IsStrategy sees f) {S : Set V} (hS : S.Infinite) :
    hats V {x | ∀ j ∈ S, f x j = x j} = 0 := by
  let u := hS.natEmbedding
  let S' : Set V := Set.range fun n => (u n : V)
  have hinj : Function.Injective fun n => (u n : V) := Subtype.val_injective.comp u.injective
  have hS' : S'.Infinite := Set.infinite_range_of_injective hinj
  have mj (j : V) : MeasurableSet {x : V → Bool | f x j = x j} :=
    measurableSet_eq_fun ((measurable_pi_apply j).comp hf.meas) (measurable_pi_apply j)
  have mW : MeasurableSet {x | ∀ j ∈ S', f x j = x j} := by
    have : {x | ∀ j ∈ S', f x j = x j} = ⋂ n, {x | f x (u n) = x (u n)} := by
      ext x; simp [S']
    rw [this]; exact MeasurableSet.iInter fun n => mj _
  have sub : {x | ∀ j ∈ S, f x j = x j} ⊆ {x | ∀ j ∈ S', f x j = x j} := by
    rintro x hx _ ⟨n, rfl⟩
    exact hx _ (u n).2
  refine measure_mono_null sub (null_of_flip mW hS' fun i hi => ?_)
  · rw [show _ ∩ _ = (∅ : Set (V → Bool)) from ?_, measure_empty]
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := hx.1 i hi
    have h2 : f (flip1 i x) i = flip1 i x i := hx.2 i hi
    have h3 : f (flip1 i x) i = f x i := hf.sight i _ _ fun k hk => by
      have : k ≠ i := fun e => hirr i (e ▸ hk)
      simp [flip1, this]
    rw [h3, h1] at h2
    simp [flip1] at h2

section Shared

variable {Λ : Type*} [MeasurableSpace Λ] (ρ : Measure Λ) [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
/-- **Shared randomness does not help.** Infinitely many players, nobody sees their own hat; for
each value `l` of the shared randomness a strategy `f l`, jointly measurable. All but finitely many
players win with probability `0`. -/
theorem cofinite_win_null [Infinite V] {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i)
    {f : Λ → (V → Bool) → V → Bool} (hm : Measurable fun p : Λ × (V → Bool) => f p.1 p.2)
    (hs : ∀ l j x y, (∀ i, sees j i → x i = y i) → f l x j = f l y j) :
    (ρ.prod (hats V)) {p | {j | f p.1 p.2 j ≠ p.2 j}.Finite} = 0 := by
  let u := Infinite.natEmbedding V
  let E : ℕ → Set (Λ × (V → Bool)) := fun n => {p | ∀ m, n ≤ m → f p.1 p.2 (u m) = p.2 (u m)}
  have mE (n : ℕ) : MeasurableSet (E n) := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => measurableSet_eq_fun
      ((measurable_pi_apply (u m)).comp hm) ((measurable_pi_apply (u m)).comp measurable_snd)
  have hE (n : ℕ) : (ρ.prod (hats V)) (E n) = 0 := by
    refine (Measure.measure_prod_null (mE n)).2 (ae_of_all _ fun l => ?_)
    have hf : IsStrategy sees (f l) := ⟨hm.comp measurable_prodMk_left, hs l⟩
    have hS : (u '' Set.Ici n).Infinite := (Set.Ici_infinite n).image u.injective.injOn
    have sub : Prod.mk l ⁻¹' E n ⊆ {x | ∀ j ∈ u '' Set.Ici n, f l x j = x j} := by
      rintro x hx _ ⟨m, hm', rfl⟩
      exact hx m hm'
    exact measure_mono_null sub (all_win_null hirr hf hS)
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hE)
  have hfin : {m : ℕ | f p.1 p.2 (u m) ≠ p.2 (u m)}.Finite :=
    Set.Finite.preimage u.injective.injOn hp
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine Set.mem_iUnion.2 ⟨N + 1, fun m hle => ?_⟩
  by_contra hc
  have := hN hc
  omega

/-- **The box is not classical on true colourings.** With infinitely many players no strategy with
shared randomness, measurable in both together, has the joint guesses of the box, not even for
almost every colouring. -/
theorem box_not_mixture [Countable V] [Infinite V] {sees : V → V → Prop} (hirr : ∀ i, ¬ sees i i)
    {f : Λ → (V → Bool) → V → Bool} (hm : Measurable fun p : Λ × (V → Bool) => f p.1 p.2)
    (hs : ∀ l j x y, (∀ i, sees j i → x i = y i) → f l x j = f l y j) :
    ¬ ∀ᵐ x ∂hats V, onColours (box V) x = ρ.map fun l => f l x := by
  intro h
  let A : Set (Λ × (V → Bool)) := {p | ∀ j, f p.1 p.2 j = p.2 j}
  have mA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_eq_fun
      ((measurable_pi_apply j).comp hm) ((measurable_pi_apply j).comp measurable_snd)
  have hA : (ρ.prod (hats V)) A = 0 :=
    measure_mono_null (fun p hp => by simp [show ∀ j, f p.1 p.2 j = p.2 j from hp])
      (cofinite_win_null ρ hirr hm hs)
  rw [Measure.prod_apply_symm mA, lintegral_eq_zero_iff (measurable_measure_prodMk_right mA)] at hA
  obtain ⟨x, h1, h2⟩ := (h.and hA).exists
  have mx : Measurable fun l => f l x := hm.comp measurable_prodMk_right
  have e : ρ.map (fun l => f l x) {x} = 0 := by
    rw [Measure.map_apply mx (measurableSet_singleton x)]
    refine measure_mono_null (fun l hl => ?_) h2
    exact fun j => congrFun (show f l x = x from hl) j
  rw [← h1, box_true] at e
  simp at e

/-! ## Two players on arbitrary reports -/

/-- Player `b` is told `v`, everybody else is told `u`. -/
noncomputable def told (b : V) (u v : V → Bool) : V → V → Bool := fun j => if j = b then v else u

/-- The answers of two near players differ as the parity of the differences of their reports. -/
lemma pair_ae [Countable V] (y : V → V → Bool) {a b : V} (h : Near (own y a) (own y b)) :
    ∀ᵐ w ∂box V y, w b = xor (w a) (odd (own y a) (own y b)) := by
  have ms : MeasurableSet {w : V → Bool | w b = xor (w a) (odd (own y a) (own y b))} :=
    measurableSet_eq_fun (measurable_pi_apply b) ((measurable_of_countable fun c : Bool =>
      xor c (odd (own y a) (own y b))).comp (measurable_pi_apply a))
  rw [box_eq_parityOf]
  exact (ae_map_iff (measurable_parity_answers y).aemeasurable ms).2
    (ae_of_all _ fun g => parityOf_near g h)

/-- **Two players of the box are not classical on arbitrary reports.** Infinitely many hats, two
players `a ≠ b`. No probability space of shared randomness with answers `g (l, u)` and `h (l, v)`,
each jointly measurable, has the box's joint law of the two answers for all reports `u, v`. -/
theorem pair_not_classical [Countable V] [Infinite V] {a b : V} (hab : a ≠ b)
    {g h : Λ × (V → Bool) → Bool} (hg : Measurable g) (hh : Measurable h) :
    ¬ ∀ u v, (box V (told b u v)).map (fun w => (w a, w b)) = ρ.map fun l => (g (l, u), h (l, v)) := by
  intro H
  have own_a (u v : V → Bool) : own (told b u v) a = Function.update u a false := by
    simp [own, told, hab]
  have own_b (u v : V → Bool) : own (told b u v) b = Function.update v b false := by
    simp [own, told]
  have mw : Measurable fun w : V → Bool => (w a, w b) := by fun_prop
  -- the relation between the two answers, for near reports
  have rel (u v : V → Bool) (hn : Near (Function.update u a false) (Function.update v b false)) :
      ∀ᵐ l ∂ρ, h (l, v) = xor (g (l, u))
        (odd (Function.update u a false) (Function.update v b false)) := by
    have h1 := pair_ae (told b u v) (a := a) (b := b) (by rw [own_a, own_b]; exact hn)
    rw [own_a, own_b] at h1
    let s : Set (Bool × Bool) := {q | q.2 = xor q.1
      (odd (Function.update u a false) (Function.update v b false))}
    have ms : MeasurableSet s := (Set.toFinite s).measurableSet
    have ml : Measurable fun l => (g (l, u), h (l, v)) :=
      (hg.comp measurable_prodMk_right).prodMk (hh.comp measurable_prodMk_right)
    have h2 : ∀ᵐ q ∂(box V (told b u v)).map (fun w => (w a, w b)), q ∈ s :=
      (ae_map_iff mw.aemeasurable ms).2 h1
    rw [H u v] at h2
    exact (ae_map_iff ml.aemeasurable ms).1 h2
  have near0 (u : V → Bool) : Near (Function.update u a false) (Function.update u b false) :=
    near_iff.2 ⟨{a, b}, fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]⟩
  -- changing one far hat changes the answer of `b`
  have flip (k : V) (hk : k ≠ b) (u : V → Bool) : ∀ᵐ l ∂ρ, h (l, flip1 k u) = !h (l, u) := by
    have e : ∀ i ∉ ({k} : Finset V),
        Function.update u b false i = Function.update (flip1 k u) b false i := by
      intro i hi
      have hi : i ≠ k := by simpa using hi
      by_cases hib : i = b
      · subst hib; simp
      · simp [hib, flip1, hi]
    have n2 : Near (Function.update u b false) (Function.update (flip1 k u) b false) :=
      near_iff.2 ⟨{k}, e⟩
    have o2 : odd (Function.update u b false) (Function.update (flip1 k u) b false) = true := by
      rw [odd_eq_sum {k} e]; simp [flip1, hk]
    filter_upwards [rel u u (near0 u), rel u (flip1 k u) ((near0 u).trans n2)] with l h1 h2
    rw [h2, odd_trans (near0 u) n2, o2, h1, Bool.xor_true, Bool.xor_not]
  have mh (l : Λ) : Measurable fun u => h (l, u) := hh.comp measurable_prodMk_left
  have mf (k : V) : Measurable fun p : Λ × (V → Bool) => h (p.1, flip1 k p.2) :=
    hh.comp (measurable_fst.prodMk ((measurable_flip1 k).comp measurable_snd))
  have key : ∀ᵐ l ∂ρ, ∀ k : V, k ≠ b → ∀ᵐ u ∂hats V, h (l, flip1 k u) = !h (l, u) := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k = b
    · exact ae_of_all _ fun l hc => absurd hk hc
    have ms : MeasurableSet {p : Λ × (V → Bool) | h (p.1, flip1 k p.2) = !h (p.1, p.2)} :=
      measurableSet_eq_fun (mf k) ((measurable_of_countable not).comp hh)
    have h1 : ∀ᵐ p ∂ρ.prod (hats V), h (p.1, flip1 k p.2) = !h (p.1, p.2) := by
      rw [ae_iff]
      change (ρ.prod (hats V)) {p | h (p.1, flip1 k p.2) = !h (p.1, p.2)}ᶜ = 0
      rw [Measure.prod_apply_symm ms.compl]
      simp only [lintegral_eq_zero_iff (measurable_measure_prodMk_right ms.compl)]
      exact ae_of_all _ fun u => flip k hk u
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with l hl _ using hl
  obtain ⟨l, hl⟩ := key.exists
  have hS : ({b}ᶜ : Set V).Infinite := (Set.finite_singleton b).infinite_compl
  have null (c : Bool) : hats V {u | h (l, u) = c} = 0 := by
    refine null_of_flip (mh l (measurableSet_singleton c)) hS fun k hk => ?_
    refine measure_mono_null (fun u hu => ?_) (ae_iff.1 (hl k hk))
    have h1 : h (l, u) = c := hu.1
    have h2 : h (l, flip1 k u) = c := hu.2
    simp [h1, h2]
  have : hats V Set.univ = 0 := measure_mono_null
    (fun u _ => by cases hc : h (l, u) <;> simp [hc]) (measure_union_null (null true) (null false))
  simp at this

end Shared

/-! ## Finitely many players on true colourings -/

/-- The players of `F` guess that the number of `true` hats in `F` is even. -/
noncomputable def parityOn (F : Finset V) (x : V → Bool) (j : V) : Bool :=
  decide (Odd (∑ i ∈ F.erase j, if x i = true then 1 else 0))

lemma parityOn_strategy (F : Finset V) : IsStrategy (fun j i => j ≠ i) (parityOn F) := by
  refine ⟨Measurable.of_eval fun j => ?_, fun j x y h => ?_⟩
  · exact (measurable_of_countable fun n : ℕ => decide (Odd n)).comp
      (Finset.measurable_fun_sum _ fun i _ => (measurable_of_countable fun b : Bool =>
        if b = true then 1 else 0).comp (measurable_pi_apply i))
  · unfold parityOn
    rw [Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi).symm]]

lemma opp_strategy {sees : V → V → Prop} {f : (V → Bool) → V → Bool} (hf : IsStrategy sees f) :
    IsStrategy sees fun x => opp (f x) :=
  ⟨Measurable.of_eval fun j => (measurable_of_countable not).comp
    ((measurable_pi_apply j).comp hf.meas), fun j x y h => by simp [opp, hf.sight j x y h]⟩

/-- **On true colourings a finite set `F` of players is classical**: their guesses under the box
are those of a strategy or of the opposite strategy, each with probability `1/2`. -/
theorem finite_classical [Countable V] [Nonempty V] (F : Finset V) :
    ∃ f, IsStrategy (fun j i : V => j ≠ i) f ∧ IsStrategy (fun j i : V => j ≠ i) (fun x => opp (f x)) ∧
      ∀ x, (onColours (box V) x).map F.restrict =
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (f x) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (opp (f x))).map
          F.restrict := by
  refine ⟨parityOn F, parityOn_strategy F, opp_strategy (parityOn_strategy F), fun x => ?_⟩
  have mr := measurable_restr F
  have ex (z : V → Bool) : ((2⁻¹ : ℝ≥0∞) • Measure.dirac z
      + (2⁻¹ : ℝ≥0∞) • Measure.dirac (opp z)).map F.restrict
      = (2⁻¹ : ℝ≥0∞) • Measure.dirac (F.restrict z)
        + (2⁻¹ : ℝ≥0∞) • Measure.dirac (F.restrict (opp z)) := by
    rw [Measure.map_add _ _ mr, Measure.map_smul _ mr.aemeasurable,
      Measure.map_smul _ mr.aemeasurable, Measure.map_dirac' mr, Measure.map_dirac' mr]
  rw [box_true, ex, ex]
  have hsum (j : V) (hj : j ∈ F) : (∑ i ∈ F, if x i = true then 1 else 0)
      = (if x j = true then 1 else 0) + ∑ i ∈ F.erase j, if x i = true then 1 else 0 :=
    (Finset.add_sum_erase F _ hj).symm
  by_cases ho : Odd (∑ i ∈ F, if x i = true then 1 else 0)
  · have e (j : V) (hj : j ∈ F) : parityOn F x j = !x j := by
      rw [hsum j hj] at ho
      unfold parityOn
      cases hx : x j <;> simp [hx, Nat.odd_add] at ho ⊢ <;> simpa using ho
    have e1 : F.restrict (parityOn F x) = F.restrict (opp x) := funext fun j => e j.1 j.2
    have e2 : F.restrict (opp (parityOn F x)) = F.restrict x :=
      funext fun j => by simp [opp, e j.1 j.2]
    rw [e1, e2, add_comm]
  · have e (j : V) (hj : j ∈ F) : parityOn F x j = x j := by
      rw [hsum j hj] at ho
      unfold parityOn
      cases hx : x j <;> simp [hx, Nat.odd_add] at ho ⊢ <;> simpa using ho
    have e1 : F.restrict (parityOn F x) = F.restrict x := funext fun j => e j.1 j.2
    have e2 : F.restrict (opp (parityOn F x)) = F.restrict (opp x) :=
      funext fun j => by simp [opp, e j.1 j.2]
    rw [e1, e2]

/-! ## The same mixture without measurability -/

/-- **With the axiom of choice the box on true colourings is a mixture of two strategies.** For
infinitely many players there is `f`, in which no player uses their own hat, with everybody right or
everybody wrong on every colouring, such that the box says `f x` or the opposite with probability
`1/2` each. No such `f` is measurable. -/
theorem choice_mixture [Countable V] [Infinite V] :
    ∃ f : (V → Bool) → V → Bool, (∀ j x y, (∀ i, j ≠ i → x i = y i) → f x j = f y j) ∧
      (∀ x, f x = x ∨ f x = opp x) ∧
      (∀ x, onColours (box V) x =
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (f x) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (opp (f x))) ∧
      ¬ Measurable f := by
  let p : (V → Bool) → Bool := parityOf fun _ => false
  let f : (V → Bool) → V → Bool := fun x j => p (own (fun _ => x) j)
  have hs : ∀ j x y, (∀ i, j ≠ i → x i = y i) → f x j = f y j := fun j x y h =>
    congrArg p (own_congr h)
  have hp (x : V → Bool) (j : V) : f x j = xor (p x) (x j) := by
    have e : ∀ i ∉ ({j} : Finset V), x i = own (fun _ => x) j i := by
      intro i hi
      have hi : i ≠ j := by simpa using hi
      simp [own, hi]
    have h1 := parityOf_near (fun _ => false) (near_iff.2 ⟨{j}, e⟩)
    have h2 : odd x (own (fun _ => x) j) = x j := by
      rw [odd_eq_sum {j} e]; cases h : x j <;> simp [own, h]
    rw [h2] at h1
    exact h1
  have hor (x : V → Bool) : f x = x ∨ f x = opp x := by
    cases h : p x
    · exact Or.inl (funext fun j => by simp [hp, h])
    · exact Or.inr (funext fun j => by simp [hp, h, opp])
  have oo (x : V → Bool) : opp (opp x) = x := funext fun j => by simp [opp]
  refine ⟨f, hs, hor, fun x => ?_, fun hm => ?_⟩
  · rw [box_true]
    rcases hor x with h | h
    · rw [h]
    · rw [h, oo, add_comm]
  · have hf : IsStrategy (fun j i : V => j ≠ i) f := ⟨hm, hs⟩
    have n1 := all_win_null (fun i h => h rfl) hf Set.infinite_univ
    have n2 := all_win_null (fun i h => h rfl) (opp_strategy hf) Set.infinite_univ
    have : hats V Set.univ = 0 := by
      refine measure_mono_null (fun x _ => ?_) (measure_union_null n1 n2)
      rcases hor x with h | h
      · exact Or.inl fun j _ => congrFun h j
      · exact Or.inr fun j _ => by show opp (f x) j = x j; rw [h, oo]
    simp at this

/-! ## Witnesses and instances -/

theorem null_of_flip_nonvacuous : ∃ (W : Set (ℕ → Bool)) (S : Set ℕ), MeasurableSet W ∧ S.Infinite ∧
    ∀ i ∈ S, hats ℕ (W ∩ flip1 i ⁻¹' W) = 0 := by
  refine ⟨{fun _ => false}, Set.univ, measurableSet_singleton _, Set.infinite_univ, fun i _ => ?_⟩
  rw [show _ ∩ _ = (∅ : Set (ℕ → Bool)) from ?_, measure_empty]
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  rw [Set.mem_singleton_iff] at h1
  subst h1
  simpa [flip1] using congrFun (Set.mem_singleton_iff.1 h2) i

/-- One single colouring of infinitely many hats has probability `0`. -/
theorem null_of_flip_instance : hats ℕ {fun _ => false} = 0 := by
  refine null_of_flip (measurableSet_singleton _) Set.infinite_univ fun i _ => ?_
  rw [show _ ∩ _ = (∅ : Set (ℕ → Bool)) from ?_, measure_empty]
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  rw [Set.mem_singleton_iff] at h1
  subst h1
  simpa [flip1] using congrFun (Set.mem_singleton_iff.1 h2) i

lemma next_measurable :
    Measurable fun (p : Bool × (ℕ → Bool)) (j : ℕ) => xor p.1 (p.2 (j + 1)) := by
  refine Measurable.of_eval fun j => ?_
  exact (measurable_of_countable fun q : Bool × Bool => xor q.1 q.2).comp
    (measurable_fst.prodMk ((measurable_pi_apply (j + 1)).comp measurable_snd))

/-- A shared coin decides whether everybody names the next hat or its opposite. -/
theorem cofinite_win_null_instance :
    (HatGame.fair.prod (hats ℕ)) {p | {j | (xor p.1 (p.2 (j + 1))) ≠ p.2 j}.Finite} = 0 :=
  cofinite_win_null (sees := fun j i : ℕ => j ≠ i) (f := fun l x j => xor l (x (j + 1)))
    HatGame.fair (fun _ h => h rfl) next_measurable
    fun l j _ _ h => congrArg (xor l) (h (j + 1) (Nat.succ_ne_self j).symm)

theorem cofinite_win_null_nonvacuous :
    ∃ (sees : ℕ → ℕ → Prop) (f : Bool → (ℕ → Bool) → ℕ → Bool), (∀ i, ¬ sees i i) ∧
      (Measurable fun p : Bool × (ℕ → Bool) => f p.1 p.2) ∧
      ∀ l j x y, (∀ i, sees j i → x i = y i) → f l x j = f l y j :=
  ⟨fun j i => j ≠ i, fun l x j => xor l (x (j + 1)), fun _ h => h rfl, next_measurable,
    fun l j _ _ h => congrArg (xor l) (h (j + 1) (Nat.succ_ne_self j).symm)⟩

theorem pair_not_classical_nonvacuous : ∃ (a b : ℕ) (g h : Bool × (ℕ → Bool) → Bool),
    a ≠ b ∧ Measurable g ∧ Measurable h :=
  ⟨0, 1, fun p => p.1, fun p => p.1, by decide, measurable_fst, measurable_fst⟩

/-- Players `0` and `1` of infinitely many, with infinitely many shared fair coins. -/
theorem pair_not_classical_instance :
    ¬ ∃ g h : (ℕ → Bool) × (ℕ → Bool) → Bool, Measurable g ∧ Measurable h ∧ ∀ u v,
      (box ℕ (told 1 u v)).map (fun w => (w 0, w 1)) =
        (hats ℕ).map fun l => (g (l, u), h (l, v)) :=
  fun ⟨_, _, hg, hh, H⟩ => pair_not_classical (hats ℕ) (by decide) hg hh H

/-- Players `0, 1, 2` of infinitely many. -/
theorem finite_classical_instance :
    ∃ f, IsStrategy (fun j i : ℕ => j ≠ i) f ∧ IsStrategy (fun j i : ℕ => j ≠ i) (fun x => opp (f x)) ∧
      ∀ x, (onColours (box ℕ) x).map (Finset.range 3).restrict =
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (f x) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (opp (f x))).map
          (Finset.range 3).restrict :=
  finite_classical (Finset.range 3)

end R8.H8G.Classical

#print axioms R8.H8G.Classical.null_of_flip
#print axioms R8.H8G.Classical.all_win_null
#print axioms R8.H8G.Classical.cofinite_win_null
#print axioms R8.H8G.Classical.box_not_mixture
#print axioms R8.H8G.Classical.pair_not_classical
#print axioms R8.H8G.Classical.finite_classical
#print axioms R8.H8G.Classical.choice_mixture
#print axioms R8.H8G.Classical.null_of_flip_nonvacuous
#print axioms R8.H8G.Classical.null_of_flip_instance
#print axioms R8.H8G.Classical.cofinite_win_null_instance
#print axioms R8.H8G.Classical.cofinite_win_null_nonvacuous
#print axioms R8.H8G.Classical.pair_not_classical_nonvacuous
#print axioms R8.H8G.Classical.pair_not_classical_instance
#print axioms R8.H8G.Classical.finite_classical_instance
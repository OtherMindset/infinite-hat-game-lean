import LongTable.P_my9kpo9r_75e4zw
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The largest chance that everybody wins encodes 3-colourability

For a finite graph `G` we build a sight relation `seesW G` on the players `V × V × Fin 3`.
Under no-signalling everybody wins with probability at most `1/4`, and the value `1/4` is
attained (by a kernel, or already by a deterministic strategy) exactly when `G` is
3-colourable.

`hats`, `NoSig`, `winLaw`, `IsStrategy`, `SightSym`, `pat`, `pat_unseen` come from the imported
`R3.H3`; the two bounds `all_win_le`, `all_win_ge` from `R5.H5L.Rank`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open R3.H3

namespace R6.H6L.AllWin

variable {V : Type*}

/-- The players. -/
abbrev Pl (V : Type*) := V × V × Fin 3

/-- `Hidden G q p`: player `p` does not see player `q`. -/
def Hidden (G : SimpleGraph V) (q p : Pl V) : Prop :=
  (q.1 = q.2.1 ∧ p.1 = q.1 ∧ p.2.2 = q.2.2 + 1) ∨
    (G.Adj q.1 q.2.1 ∧ p = (q.2.1, q.2.1, q.2.2))

/-- `seesW G p q`: player `p` sees the hat of player `q`. -/
def seesW (G : SimpleGraph V) (p q : Pl V) : Prop := p ≠ q ∧ ¬ Hidden G q p

variable [Fintype V] {G : SimpleGraph V}

lemma not_sees_self (p : Pl V) : ¬ seesW G p p := fun h => h.1 rfl

/-- Two main players of one vertex: the one with the next index does not see the other. -/
lemma main_blind (v : V) (k : Fin 3) : ¬ seesW G (v, v, k + 1) (v, v, k) :=
  fun h => h.2 (Or.inl ⟨rfl, rfl, rfl⟩)

lemma copy_blind (v w : V) (k : Fin 3) : ¬ seesW G (v, w, k) (v, v, k - 1) :=
  fun h => h.2 (Or.inl ⟨rfl, rfl, (sub_add_cancel k 1).symm⟩)

section Upper

variable (κ : Kernel (Pl V → Bool) (Pl V → Bool)) [IsMarkovKernel κ]

/-- Everybody wins. -/
def allW (V : Type*) : Set (Pl V → Bool) := {w | ∀ p, w p = true}

lemma allW_le (h : NoSig (seesW G) κ) [Nonempty V] :
    (winLaw κ).real (allW V) ≤ 1 / 4 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have := R5.H5L.Rank.all_win_le (sees := seesW G) κ h
    (A := Finset.univ) (B := {(v, v, 0), (v, v, 1)}) (Finset.subset_univ _) (by
      intro F hF hne
      by_cases h0 : (v, v, (0 : Fin 3)) ∈ F
      · refine ⟨_, h0, fun j hj => ?_⟩
        have := hF hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact not_sees_self _
        · exact main_blind v 0
      · obtain ⟨i, hi⟩ := hne
        refine ⟨i, hi, fun j hj => ?_⟩
        have e : ∀ x ∈ F, x = (v, v, (1 : Fin 3)) := fun x hx => by
          have := hF hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd hx h0
          · rfl
        rw [e i hi, e j hj]; exact not_sees_self _)
  have hc : ({(v, v, 0), (v, v, 1)} : Finset (Pl V)).card = 2 := by
    rw [Finset.card_pair]; simp [Prod.ext_iff]
  have e : {w : Pl V → Bool | ∀ j ∈ (Finset.univ : Finset (Pl V)), w j = true} = allW V := by
    ext w; simp [allW]
  rw [hc, e] at this
  norm_num at this ⊢
  exact this

end Upper

/-! ## A probability of `1/4` forces a colouring -/

section Forward

variable {μ : Measure (Pl V → Bool)} [IsProbabilityMeasure μ]

lemma real_pat_unseen (hs : SightSym (seesW G) μ) {F : Finset (Pl V)} {i : Pl V}
    (hiF : i ∈ F) (hi : Unseen (seesW G) F i) (c : Pl V → Bool) :
    μ.real (pat F c) = 2⁻¹ * μ.real (pat (F.erase i) c) := by
  rw [measureReal_def, measureReal_def, pat_unseen hs hiF hi, ENNReal.toReal_mul]
  norm_num
  try congr!

lemma one_win (hs : SightSym (seesW G) μ) (p : Pl V) : μ.real {w | w p = true} = 1 / 2 := by
  have h := real_pat_unseen hs (Finset.mem_singleton_self p)
    (fun j hj => by rw [Finset.mem_singleton.1 hj]; exact not_sees_self _) fun _ => true
  have e1 : pat ({p} : Finset (Pl V)) (fun _ => true) = {w | w p = true} := by
    ext w; simp [pat]
  have e2 : pat (({p} : Finset (Pl V)).erase p) (fun _ => true) = Set.univ := by
    ext w; simp [pat]
  rw [e1, e2, probReal_univ] at h
  rw [h]; norm_num

lemma two_win (hs : SightSym (seesW G) μ) {p q : Pl V} (hne : p ≠ q) (hb : ¬ seesW G p q) :
    μ.real ({w | w p = true} ∩ {w | w q = true}) = 1 / 4 := by
  have h := real_pat_unseen hs (F := {p, q}) (i := q) (by simp) (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hb
    · exact not_sees_self _) fun _ => true
  have e1 : pat ({p, q} : Finset (Pl V)) (fun _ => true) = {w | w p = true} ∩ {w | w q = true} := by
    ext w; simp [pat]
  have e2 : pat (({p, q} : Finset (Pl V)).erase q) (fun _ => true) = {w | w p = true} := by
    have : ({p, q} : Finset (Pl V)).erase q = {p} := by
      rw [Finset.pair_comm, Finset.erase_insert (by simpa using hne.symm)]
    ext w; simp [this, pat]
  rw [e1, e2, one_win hs] at h
  rw [h]; norm_num

lemma finite_meas (s : Set (Pl V → Bool)) : MeasurableSet s := (Set.toFinite s).measurableSet

/-- If a blind pair wins then (almost surely) everybody wins. -/
lemma pair_all (hs : SightSym (seesW G) μ) (h4 : μ.real (allW V) = 1 / 4)
    {p q : Pl V} (hne : p ≠ q) (hb : ¬ seesW G p q) :
    μ (({w | w p = true} ∩ {w | w q = true}) \ allW V) = 0 := by
  have sub : allW V ⊆ {w | w p = true} ∩ {w | w q = true} := fun w hw => ⟨hw p, hw q⟩
  rw [← measureReal_eq_zero_iff, measureReal_sdiff sub (finite_meas _), two_win hs hne hb, h4]
  ring

/-- A copy wins whenever its main player does. -/
lemma copy_wins (hs : SightSym (seesW G) μ) (h4 : μ.real (allW V) = 1 / 4) (v w : V) (k : Fin 3)
    (hvw : (v, w, k) ≠ (v, v, k)) :
    μ ({x | x (v, v, k) = true} \ {x | x (v, w, k) = true}) = 0 := by
  set q : Pl V := (v, v, k - 1) with hq
  set a : Pl V := (v, v, k) with ha
  set b : Pl V := (v, w, k) with hb
  have hqa : q ≠ a := by
    rw [hq, ha]; intro h
    have h' : k - 1 = k := congrArg (fun p : Pl V => p.2.2) h
    exact (show ∀ k : Fin 3, k - 1 ≠ k by decide) k h'
  have hqb : q ≠ b := by
    rw [hq, hb]; intro h
    have h' : k - 1 = k := congrArg (fun p : Pl V => p.2.2) h
    exact (show ∀ k : Fin 3, k - 1 ≠ k by decide) k h'
  have hab : a ≠ b := hvw.symm
  have ba : ¬ seesW G a q := by
    have := copy_blind (G := G) v v k; exact this
  have bb : ¬ seesW G b q := copy_blind v w k
  have uq : Unseen (seesW G) {q, a, b} q := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact not_sees_self _
    · exact ba
    · exact bb
  have er : ({q, a, b} : Finset (Pl V)).erase q = {a, b} :=
    Finset.erase_insert (by simp [hqa, hqb])
  -- the event "`a` wins, `b` loses", with `q` winning or not
  have key : ∀ c : Pl V → Bool, c a = true → c b = false →
      μ.real (pat {q, a, b} c) = 2⁻¹ * μ.real (pat {a, b} c) := fun c _ _ => by
    rw [real_pat_unseen hs (by simp) uq c, er]
  let c : Pl V → Bool := fun p => if p = b then false else true
  have ca : c a = true := by simp [c, hab]
  have cb : c b = false := by simp [c]
  have cq : c q = true := by simp [c, hqb]
  have z : μ.real (pat {q, a, b} c) = 0 := by
    have hz := pair_all hs h4 hqa.symm ba
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun x hx => ?_) hz
    have xa : x a = true := by rw [← ca]; exact hx a (by simp)
    have xq : x q = true := by rw [← cq]; exact hx q (by simp)
    have xb : x b = false := by rw [← cb]; exact hx b (by simp)
    exact ⟨⟨xa, xq⟩, fun h => by simp [h b] at xb⟩
  have := key c ca cb
  rw [z] at this
  have e : pat {a, b} c = {x | x a = true} \ {x | x b = true} := by
    ext x; simp [pat, ca, cb]
  rw [e] at this
  rw [← measureReal_eq_zero_iff]
  linarith

end Forward

/-- **A value of `1/4` forces a proper 3-colouring.** -/
theorem colorable_of_eq (κ : Kernel (Pl V → Bool) (Pl V → Bool)) [IsMarkovKernel κ]
    (h : NoSig (seesW G) κ) (h4 : (winLaw κ).real (allW V) = 1 / 4) : G.Colorable 3 := by
  set μ := winLaw κ with hμ
  have hs : SightSym (seesW G) μ := winLaw_sightSym κ h.flip
  let E : V → Fin 3 → Set (Pl V → Bool) := fun v k => {x | x (v, v, k) = true} \ allW V
  have sub1 : ∀ p : Pl V, allW V ⊆ {w | w p = true} := fun p w hw => hw p
  have E4 : ∀ v k, μ.real (E v k) = 1 / 4 := fun v k => by
    rw [measureReal_sdiff (sub1 _) (finite_meas _), one_win hs, h4]; norm_num
  have dis : ∀ v k l, k ≠ l → μ (E v k ∩ E v l) = 0 := by
    intro v k l hkl
    have h3 : l = k + 1 ∨ k = l + 1 :=
      (show ∀ k l : Fin 3, k ≠ l → l = k + 1 ∨ k = l + 1 by decide) k l hkl
    have key : ∀ k : Fin 3, μ (E v k ∩ E v (k + 1)) = 0 := fun k => by
      have hne : ((v, v, k + 1) : Pl V) ≠ (v, v, k) := fun e =>
        (show ∀ k : Fin 3, k + 1 ≠ k by decide) k (congrArg (fun p : Pl V => p.2.2) e)
      refine measure_mono_null (fun x hx => ?_) (pair_all hs h4 hne (main_blind v k))
      exact ⟨⟨hx.2.1, hx.1.1⟩, hx.1.2⟩
    rcases h3 with rfl | rfl
    · exact key k
    · rw [Set.inter_comm]; exact key l
  have cover : ∀ v, μ ((allW V)ᶜ \ (E v 0 ∪ E v 1 ∪ E v 2)) = 0 := by
    intro v
    have u1 : μ.real (E v 0 ∪ E v 1) = 1 / 2 := by
      rw [measureReal_union₀ (finite_meas _).nullMeasurableSet (dis v 0 1 (by decide)), E4, E4]
      norm_num
    have u2 : μ.real (E v 0 ∪ E v 1 ∪ E v 2) = 3 / 4 := by
      have : μ ((E v 0 ∪ E v 1) ∩ E v 2) = 0 := by
        rw [Set.union_inter_distrib_right]
        exact measure_union_null (dis v 0 2 (by decide)) (dis v 1 2 (by decide))
      rw [measureReal_union₀ (finite_meas _).nullMeasurableSet this, u1, E4]
      norm_num
    have sub : E v 0 ∪ E v 1 ∪ E v 2 ⊆ (allW V)ᶜ := by
      rintro x ((h | h) | h) <;> exact h.2
    rw [← measureReal_eq_zero_iff, measureReal_sdiff sub (finite_meas _),
      probReal_compl_eq_one_sub (finite_meas _), h4, u2]
    norm_num
  let B1 : Set (Pl V → Bool) := ⋃ v, (allW V)ᶜ \ (E v 0 ∪ E v 1 ∪ E v 2)
  let B2 : Set (Pl V → Bool) := ⋃ t : V × V × Fin 3, ⋃ (_ : t ≠ (t.1, t.1, t.2.2)),
    {x | x (t.1, t.1, t.2.2) = true} \ {x | x t = true}
  let B3 : Set (Pl V → Bool) := ⋃ p : Pl V, ⋃ q : Pl V, ⋃ (_ : p ≠ q ∧ ¬ seesW G p q),
    ({w | w p = true} ∩ {w | w q = true}) \ allW V
  have null : μ (B1 ∪ B2 ∪ B3) = 0 := by
    refine measure_union_null (measure_union_null (measure_iUnion_null cover)
      (measure_iUnion_null fun t => measure_iUnion_null fun ht => ?_))
      (measure_iUnion_null fun p => measure_iUnion_null fun q => measure_iUnion_null fun hpq => ?_)
    · exact copy_wins hs h4 t.1 t.2.1 t.2.2 ht
    · exact pair_all hs h4 hpq.1 hpq.2
  have : ∃ x ∈ (allW V)ᶜ, x ∉ B1 ∪ B2 ∪ B3 := by
    by_contra hc
    push Not at hc
    have h0 : μ (allW V)ᶜ = 0 := measure_mono_null hc null
    rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub (finite_meas _), h4] at h0
    norm_num at h0
  obtain ⟨x, hx, hn⟩ := this
  simp only [Set.mem_union, not_or] at hn
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn
  have hc : ∀ v, ∃ k : Fin 3, x (v, v, k) = true := by
    intro v
    by_contra hk
    push Not at hk
    refine n1 (Set.mem_iUnion.2 ⟨v, hx, ?_⟩)
    rintro ((h | h) | h)
    · exact hk 0 h.1
    · exact hk 1 h.1
    · exact hk 2 h.1
  choose c hc using hc
  have copy : ∀ v w : V, x (v, w, c v) = true := by
    intro v w
    by_cases e : ((v, w, c v) : Pl V) = (v, v, c v)
    · rw [e]; exact hc v
    by_contra hf
    exact n2 (Set.mem_iUnion.2 ⟨(v, w, c v), Set.mem_iUnion.2 ⟨e, hc v, hf⟩⟩)
  refine ⟨SimpleGraph.Coloring.mk c fun {v w} hvw heq => ?_⟩
  have hne : ((w, w, c v) : Pl V) ≠ (v, w, c v) := fun e =>
    G.ne_of_adj hvw (congrArg (fun p : Pl V => p.1) e).symm
  have blind : ¬ seesW G (w, w, c v) (v, w, c v) := fun h => h.2 (Or.inr ⟨hvw, rfl⟩)
  have w1 : x (w, w, c v) = true := by rw [heq]; exact hc w
  refine n3 (Set.mem_iUnion.2 ⟨(w, w, c v), Set.mem_iUnion.2 ⟨(v, w, c v),
    Set.mem_iUnion.2 ⟨⟨hne, blind⟩, ⟨w1, copy v w⟩, hx⟩⟩⟩)

/-! ## A colouring gives a strategy -/

private def u (a : Fin 3) (i : Fin 2) : Bool := decide (a = 2 ∨ a.val = i.val)

private def perp (a : Fin 3) (i : Fin 2) : Bool := decide (a = 2 ∨ a.val ≠ i.val)

private lemma odd_of : ∀ a b : Fin 3, a ≠ b →
    Odd (Finset.univ.filter fun w => u a w = true ∧ perp b w = true).card := by decide

private lemma even_of : ∀ a : Fin 3,
    ¬ Odd (Finset.univ.filter fun w => u a w = true ∧ perp a w = true).card := by decide

/-- **A proper 3-colouring gives a deterministic strategy with value at least `1/4`.** -/
theorem strategy_of_colorable (hc : G.Colorable 3) :
    ∃ f, IsStrategy (seesW G) f ∧ (1 / 4 : ℝ) ≤ (hats (Pl V)).real {x | ∀ p, f x p = x p} := by
  obtain ⟨c⟩ := hc
  let col : Pl V → Fin 3 := fun p => c p.1 + p.2.2
  let e : Pl V → Fin 3 := fun q =>
    if q.1 = q.2.1 then c q.1 + q.2.2 + 1
    else if G.Adj q.1 q.2.1 then c q.2.1 + q.2.2 else col q + 1
  have F1 : ∀ a k : Fin 3, a + k ≠ a + k + 1 := by decide
  have he : ∀ q, col q ≠ e q := by
    intro q
    simp only [e, col]
    split_ifs with h1 h2
    · exact F1 _ _
    · exact fun h => c.valid h2 (add_right_cancel h)
    · exact F1 _ _
  have hid : ∀ q p : Pl V, Hidden G q p → col p = e q := by
    rintro q p (⟨h1, h2, h3⟩ | ⟨h1, rfl⟩)
    · simp only [e, ite_eq_left h1, col, h2, h3, add_assoc]
    · have : q.1 ≠ q.2.1 := G.ne_of_adj h1
      simp only [e, ite_eq_right this, ite_eq_left h1, col]
  obtain ⟨f, hf, h⟩ := R5.H5L.Rank.all_win_ge (sees := seesW G) (W := Fin 2) Finset.univ
    (fun p => u (col p)) (fun q => perp (e q))
    (fun i _ => odd_of _ _ (he i)) (by
      intro j _ i _ hij hodd
      refine ⟨hij.symm, fun hh => even_of (e i) ?_⟩
      rwa [hid i j hh] at hodd)
  refine ⟨f, hf, le_trans (le_of_eq (by norm_num)) (h.trans (le_of_eq ?_))⟩
  congr 1
  ext x
  simp

/-- The model of a deterministic strategy. -/
lemma det_noSig {f : (Pl V → Bool) → Pl V → Bool} (hf : IsStrategy (seesW G) f) :
    NoSig (seesW G) (Kernel.deterministic f hf.meas) := by
  intro F x y hxy
  rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
    Measure.map_dirac' (measurable_restr F), Measure.map_dirac' (measurable_restr F)]
  congr 1
  funext k
  exact hf.sight k.1 _ _ fun i hi => hxy k.1 k.2 i hi

lemma det_win {f : (Pl V → Bool) → Pl V → Bool} (hf : IsStrategy (seesW G) f) :
    (winLaw (Kernel.deterministic f hf.meas)).real (allW V)
      = (hats (Pl V)).real {x | ∀ p, f x p = x p} := by
  have m : Measurable fun x : Pl V → Bool => (x, f x) := measurable_id.prodMk hf.meas
  rw [measureReal_def, measureReal_def, winLaw, play, Measure.compProd_deterministic,
    Measure.map_map measurable_wins m, Measure.map_apply (measurable_wins.comp m) (finite_meas _)]
  congr 2
  ext x
  simp [allW, wins]

/-- **The bound.** Everybody wins with probability at most `1/4` in every no-signalling model. -/
theorem all_win_le_quarter [Nonempty V] (κ : Kernel (Pl V → Bool) (Pl V → Bool)) [IsMarkovKernel κ]
    (h : NoSig (seesW G) κ) : (winLaw κ).real {w | ∀ p, w p = true} ≤ 1 / 4 :=
  allW_le κ h

/-- **The value `1/4` is attained by a no-signalling model iff `G` is 3-colourable.** -/
theorem quarter_iff_colorable [Nonempty V] :
    (∃ κ : Kernel (Pl V → Bool) (Pl V → Bool), IsMarkovKernel κ ∧ NoSig (seesW G) κ ∧
      (winLaw κ).real {w | ∀ p, w p = true} = 1 / 4) ↔ G.Colorable 3 := by
  constructor
  · rintro ⟨κ, _, h, h4⟩
    exact colorable_of_eq κ h h4
  · intro hc
    obtain ⟨f, hf, h⟩ := strategy_of_colorable hc
    refine ⟨Kernel.deterministic f hf.meas, inferInstance, det_noSig hf, ?_⟩
    have := allW_le (G := G) _ (det_noSig hf)
    rw [det_win hf] at this
    change (winLaw _).real (allW V) = _
    rw [det_win hf]
    exact le_antisymm this h

/-- **The same for deterministic strategies.** -/
theorem strategy_quarter_iff_colorable [Nonempty V] :
    (∃ f, IsStrategy (seesW G) f ∧ (hats (Pl V)).real {x | ∀ p, f x p = x p} = 1 / 4) ↔
      G.Colorable 3 := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact colorable_of_eq (Kernel.deterministic f hf.meas) (det_noSig hf) (by rw [det_win hf, h])
  · intro hc
    obtain ⟨f, hf, h⟩ := strategy_of_colorable hc
    have := allW_le (G := G) _ (det_noSig hf)
    rw [det_win hf] at this
    exact ⟨f, hf, le_antisymm this h⟩

end R6.H6L.AllWin

#print axioms R6.H6L.AllWin.all_win_le_quarter
#print axioms R6.H6L.AllWin.quarter_iff_colorable
#print axioms R6.H6L.AllWin.strategy_quarter_iff_colorable
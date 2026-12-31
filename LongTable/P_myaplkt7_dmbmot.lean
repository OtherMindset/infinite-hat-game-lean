import LongTable.P_myapjgdh_j13hwe

/-!
# One tuple of guesses for many reports, II: the law does not depend on the levels

`run sees κ e z l` is the law of the tuple of guesses for the colourings `z a` after the steps
through the increasing levels in `l` (last level first).

* `run_marg`: member `a` has the law that `κ` gives for `z a`, on the last level.
* `run_inv`: members whose colourings agree on the hats seen by a level have the same guesses there.
* `run_unique`: for the members in a finite set `F` the law does not depend on the levels, as long as
  every set of players on whose views two colourings of `F` agree is a level.
* `levels`: a choice of levels for `F` that depends measurably on the colourings.
-/

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical unitInterval

namespace R8.H8F.Tuple

open R8.H8D.Count

section Run

variable {V : Type*} [Countable V] (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool))
  [IsMarkovKernel κ] (e : V → ℕ)

local notation "Ω" => V → Bool

/-- The law of the tuple of guesses after sampling the levels in `l`, last level first. -/
noncomputable def run (z : V → Ω) : List Ω → Measure (V → Ω)
  | [] => Measure.dirac fun _ _ => false
  | E :: l => ((run z l).prod unif).map (uncurry (ts sees κ e (top l) E z))

instance run_prob (z : V → Ω) : ∀ l, IsProbabilityMeasure (run sees κ e z l)
  | [] => by rw [run]; infer_instance
  | E :: l => by
    have := run_prob z l
    exact prob_map _ (measurable_ts sees κ e _ E z)

variable {sees} {s' : V → V → Prop}

lemma run_marg (hκ : NoSig sees κ) (z : V → Ω) (a : V) :
    ∀ l, Ok s' l → (run sees κ e z l).map (fun s => s a) = nu sees κ (top l) (z a)
  | [], _ => by
    have m : Measurable fun s : V → Ω => s a := measurable_pi_apply a
    rw [run, Measure.map_dirac' m, nu]
    have : msk (top []) = fun _ : Ω => fun _ : V => false := rfl
    rw [this, Measure.map_const]; simp
  | E :: l, h => by
    have ih := run_marg hκ z a l h.2.2
    have m1 := measurable_st' sees κ (top l) E (z a)
    have m2 : Measurable fun s : V → Ω => s a := measurable_pi_apply a
    have m3 : Measurable fun ω : ℕ → I => ω (key sees e E z a) := by fun_prop
    have m4 : Measurable fun p : Ω × I => (p.1, st sees κ (top l) E (z a) p.1 p.2) :=
      measurable_fst.prodMk m1
    have m5 : Measurable fun g : Ω => (msk (top l) g, g) :=
      (measurable_msk' _).prodMk measurable_id
    have e1 : (fun s : V → Ω => s a) ∘ uncurry (ts sees κ e (top l) E z)
        = uncurry (st sees κ (top l) E (z a)) ∘
          Prod.map (fun s => s a) fun ω => ω (key sees e E z a) := rfl
    have e2 : unif.map (fun ω : ℕ → I => ω (key sees e E z a)) = volume :=
      Measure.infinitePi_map_eval _ _
    rw [run, Measure.map_map m2 (measurable_ts sees κ e _ E z), e1,
      ← Measure.map_map m1 (m2.prodMap m3), ← Measure.map_prod_map _ _ m2 m3, ih, e2]
    have := congrArg (Measure.map Prod.snd) (st_law κ hκ h.1 (z a))
    rw [Measure.map_map measurable_snd m4, Measure.map_map measurable_snd m5] at this
    exact this.trans Measure.map_id

/-- Guesses vanish outside the last level, and members whose reports agree on the hats seen by a
level have the same guesses for the players of this level. -/
lemma run_inv (z : V → Ω) : ∀ l, Ok s' l → ∀ᵐ s ∂run sees κ e z l,
    (∀ a, msk (top l) (s a) = s a) ∧
      ∀ a b, ∀ D ∈ {D | D ∈ top l :: l}, Agr sees D z a b → msk D (s a) = msk D (s b)
  | [], _ => by
    rw [run, ae_dirac_eq]
    exact ⟨fun a => funext fun i => rfl, fun a b D _ _ => rfl⟩
  | E :: l, h => by
    have ih := run_inv z l h.2.2
    have mm : ∀ (B : Ω) (a : V), Measurable fun s : V → Ω => msk B (s a) :=
      fun B a => (measurable_msk' B).comp (measurable_pi_apply a)
    have ms : MeasurableSet {s : V → Ω | (∀ a, msk E (s a) = s a) ∧
        ∀ a b, ∀ D ∈ {D | D ∈ E :: E :: l}, Agr sees D z a b → msk D (s a) = msk D (s b)} := by
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine (MeasurableSet.iInter fun a => measurableSet_eq_fun (mm E a)
        (measurable_pi_apply a)).inter (.iInter fun a => .iInter fun b =>
          .biInter (List.finite_toSet _).countable fun D _ => .iInter fun _ =>
            measurableSet_eq_fun (mm D a) (mm D b))
    rw [run, top_cons, ae_map_iff (measurable_ts sees κ e _ E z).aemeasurable ms]
    have ih' : ∀ᵐ p ∂(run sees κ e z l).prod unif, _ := Measure.quasiMeasurePreserving_fst.ae ih
    filter_upwards [ih'] with p ⟨h1, h2⟩
    have keep : ∀ a, msk (top l) (ts sees κ e (top l) E z p.1 p.2 a) = p.1 a := by
      intro a
      rw [← h1 a]
      funext i
      simp only [ts, st, msk_apply]
      cases top l i <;> simp
    have E1 : ∀ a b, Agr sees E z a b →
        ts sees κ e (top l) E z p.1 p.2 a = ts sees κ e (top l) E z p.1 p.2 b := by
      intro a b hab
      have hk : key sees e E z a = key sees e E z b := by
        have : ∀ c, Agr sees E z c a ↔ Agr sees E z c b := fun c =>
          ⟨fun H => H.trans hab, fun H => H.trans hab.symm⟩
        simp only [key, this]
      have hs : p.1 a = p.1 b := by
        rw [← h1 a, ← h1 b]
        exact h2 a b _ (List.mem_cons_self) (hab.mono h.1)
      have hz : msk (view sees E) (z a) = msk (view sees E) (z b) := hab
      simp only [ts, hk, hs]
      funext i
      simp only [st, hz]
    refine ⟨fun a => ?_, fun a b D hD hab => ?_⟩
    · funext i
      have := Bool.le_iff_imp.1 (h.1 i)
      have h1' := congrFun (h1 a) i
      simp only [uncurry, ts, st, msk_apply] at h1' ⊢
      cases hE : E i <;> cases ht : top l i <;> simp_all
    · have hD' : D = E ∨ D ∈ l := by
        rcases List.mem_cons.1 hD with h | h
        · exact Or.inl h
        · exact List.mem_cons.1 h
      rcases hD' with rfl | hD'
      · exact congrArg _ (E1 a b hab)
      · have ht : D ≤ top l := Ok.le_top h.2.2 hD'
        have := h2 a b D (List.mem_cons_of_mem _ hD') hab
        rw [← keep a, ← keep b, msk_msk ht, msk_msk ht] at this
        exact this
where
  Ok.le_top {D : Ω} : ∀ {l : List Ω}, Ok s' l → D ∈ l → D ≤ top l
    | E :: l, h, hD => by
      rcases List.mem_cons.1 hD with rfl | hD
      · exact le_rfl
      · exact (Ok.le_top h.2.2 hD).trans h.1

end Run

section Unique

variable {V : Type*} [Countable V] {sees s' : V → V → Prop} (κ : Kernel (V → Bool) (V → Bool))
  [IsMarkovKernel κ] {e : V → ℕ}

local notation "Ω" => V → Bool

/-- One step for the members in `F` alone. -/
noncomputable def stF (F : Finset V) (B E : Ω) (z : V → Ω)
    (W : Measure (F → Ω)) : Measure (F → Ω) :=
  (W.prod (unif.map fun ω (a : F) => ω (key sees e E z a))).map
    fun p (a : F) => st sees κ B E (z a) (p.1 a) (p.2 a)

lemma measurable_stF (F : Finset V) (B E : Ω) (z : V → Ω) :
    Measurable fun (p : (F → Ω) × (F → I)) (a : F) => st sees κ B E (z a) (p.1 a) (p.2 a) :=
  Measurable.of_eval fun a => (measurable_st' sees κ B E (z a)).comp (by fun_prop :
    Measurable fun p : (F → Ω) × (F → I) => (p.1 a, p.2 a))

omit [Countable V] in
lemma measurable_res (F : Finset V) : Measurable (F.restrict : (V → Ω) → F → Ω) :=
  Measurable.of_eval fun a => measurable_pi_apply a.1

/-- The law of the members in `F` after a step depends on their law before the step. -/
lemma run_cons_res (F : Finset V) (z : V → Ω) (E : Ω) (l : List Ω) :
    (run sees κ e z (E :: l)).map F.restrict
      = stF κ (sees := sees) (e := e) F (top l) E z ((run sees κ e z l).map F.restrict) := by
  have mk : Measurable fun (ω : ℕ → I) (a : F) => ω (key sees e E z a) := by fun_prop
  rw [run, stF, Measure.map_prod_map _ _ (measurable_res F) mk,
    Measure.map_map (measurable_stF κ F _ E z) ((measurable_res F).prodMap mk),
    Measure.map_map (measurable_res F) (measurable_ts sees κ e _ E z)]
  rfl

/-- A step uses only the part of the colouring that `E` sees. -/
lemma st_congr (B E : Ω) {x x' : Ω}
    (h : msk (view sees E) x = msk (view sees E) x') : st sees κ B E x = st sees κ B E x' := by
  funext t u i
  simp only [st, h]

/-- The law of the members in `F` depends only on what the levels see of the reports of `F`. -/
lemma run_congr (he : Injective e) (F : Finset V) {z z' : V → Ω} : ∀ l : List Ω,
    (∀ E ∈ l, ∀ a ∈ F, msk (view sees E) (z a) = msk (view sees E) (z' a)) →
      (run sees κ e z l).map F.restrict = (run sees κ e z' l).map F.restrict
  | [], _ => rfl
  | E :: l, h => by
    have hE := h E List.mem_cons_self
    rw [run_cons_res, run_cons_res, run_congr he F l fun D hD => h D (List.mem_cons_of_mem _ hD),
      stF, stF]
    have h1 : unif.map (fun (ω : ℕ → I) (a : F) => ω (key sees e E z a))
        = unif.map fun (ω : ℕ → I) (a : F) => ω (key sees e E z' a) :=
      unif_key fun a b => by
        rw [key_iff sees he, key_iff sees he, Agr, Agr, hE a a.2, hE b b.2]
    rw [h1]
    congr 1
    funext p a
    rw [st_congr κ _ E (hE a a.2)]

/-- **Adding a level** `D` below `E` changes nothing for the members in `F`, when the reports of
any two of them that agree on the hats seen by `D` agree on the hats seen by `E`. -/
lemma add_level (he : Injective e) (hκ : NoSig sees κ) (F : Finset V) (z : V → Ω)
    {l : List Ω} (hl : Ok s' l) {D E : Ω} (h1 : top l ≤ D) (h2 : D ≤ E)
    (hF : ∀ a ∈ F, ∀ b ∈ F, Agr sees D z a b → Agr sees E z a b) :
    (run sees κ e z (E :: l)).map F.restrict = (run sees κ e z (E :: D :: l)).map F.restrict := by
  set B := top l
  have mr := measurable_res F
  have mBE := measurable_ts sees κ e B E z
  have mBD := measurable_ts sees κ e B D z
  have mDE := measurable_ts sees κ e D E z
  let f : (V → Ω) → (ℕ → I) → F → Ω := fun s ω => F.restrict (ts sees κ e B E z s ω)
  let g : (V → Ω) → (ℕ → I) × (ℕ → I) → F → Ω := fun s ω =>
    F.restrict (ts sees κ e D E z (ts sees κ e B D z s ω.1) ω.2)
  have mf : Measurable (uncurry f) := mr.comp mBE
  have mg' : Measurable fun p : ((V → Ω) × (ℕ → I)) × (ℕ → I) =>
      ts sees κ e D E z (ts sees κ e B D z p.1.1 p.1.2) p.2 :=
    mDE.comp ((mBD.comp measurable_fst).prodMk measurable_snd)
  have mg : Measurable (uncurry g) := (mr.comp mg').comp MeasurableEquiv.prodAssoc.symm.measurable
  have e1 : (run sees κ e z (E :: l)).map F.restrict
      = ((run sees κ e z l).prod unif).map (uncurry f) := by
    rw [run, Measure.map_map mr mBE]; rfl
  have e2 : (run sees κ e z (E :: D :: l)).map F.restrict
      = ((run sees κ e z l).prod (unif.prod unif)).map (uncurry g) := by
    have as := (measurePreserving_prodAssoc (run sees κ e z l) unif unif).symm.map_eq
    have hu : (unif : Measure (ℕ → I)) = unif.map id := Measure.map_id.symm
    rw [run, run, top_cons, Measure.map_map mr mDE]
    conv_lhs => enter [2, 2]; rw [hu]
    rw [Measure.map_prod_map _ _ mBD measurable_id, ← as,
      Measure.map_map (mBD.prodMap measurable_id) (MeasurableEquiv.measurable _),
      Measure.map_map (mr.comp mDE)
        ((mBD.prodMap measurable_id).comp (MeasurableEquiv.measurable _))]
    rfl
  rw [e1, e2]
  refine map_prod_congr _ _ _ mf mg ?_
  have ck : ∀ᵐ s ∂run sees κ e z l, ∀ a, volume.map (st sees κ B E (z a) (s a))
      = (volume.prod volume).map fun u : I × I =>
        st sees κ D E (z a) (st sees κ B D (z a) (s a) u.1) u.2 := by
    refine ae_all_iff.2 fun a => ?_
    have := st_st κ hκ h1 h2 (z a)
    rw [← run_marg κ e hκ z a l hl] at this
    exact ae_of_ae_map (measurable_pi_apply a).aemeasurable this
  filter_upwards [ck, run_inv κ e z l hl] with s hs ⟨i1, i2⟩
  have eqs : ∀ a b : F, key sees e E z a = key sees e E z b →
      msk (view sees E) (z a) = msk (view sees E) (z b) ∧
      msk (view sees D) (z a) = msk (view sees D) (z b) ∧ s a = s b := by
    intro a b hab
    have hE := (key_iff sees he _ _ _ _).1 hab
    refine ⟨hE, hE.mono h2, ?_⟩
    rw [← i1 a, ← i1 b]
    exact i2 _ _ _ List.mem_cons_self ((hE.mono h2).mono h1)
  refine fix_classes (ι := F) (k := fun a => key sees e E z a) (k' := fun a => key sees e D z a)
    (f := fun a => st sees κ B E (z a) (s a))
    (g := fun a u => st sees κ D E (z a) (st sees κ B D (z a) (s a) u.1) u.2)
    (fun a b => ?_) (fun a => ?_) (fun a => ?_) (fun a b hab => ?_) (fun a b hab => ?_)
    fun a => hs a
  · rw [key_iff sees he, key_iff sees he]
    exact ⟨fun H => H.mono h2, hF a a.2 b b.2⟩
  · exact (measurable_st' sees κ B E (z a)).comp measurable_prodMk_left
  · exact (measurable_st' sees κ D E (z a)).comp (((measurable_st' sees κ B D (z a)).comp
      (measurable_prodMk_left.comp measurable_fst)).prodMk measurable_snd)
  · obtain ⟨q1, -, q3⟩ := eqs a b hab
    simp only [st_congr κ B E q1, q3]
  · obtain ⟨q1, q2, q3⟩ := eqs a b hab
    simp only [st_congr κ D E q1, st_congr κ B D q2, q3]

/-- A repeated level changes nothing. -/
lemma run_repeat (z : V → Ω) {l : List Ω} (hl : Ok s' l) :
    run sees κ e z (top l :: l) = run sees κ e z l := by
  have m := measurable_ts sees κ e (top l) (top l) z
  have h : ∀ᵐ p ∂(run sees κ e z l).prod unif,
      uncurry (ts sees κ e (top l) (top l) z) p = p.1 := by
    have := Measure.quasiMeasurePreserving_fst.ae (μb := run sees κ e z l)
      (μa := (run sees κ e z l).prod unif) (run_inv κ e z l hl)
    filter_upwards [this] with p hp
    funext a i
    have := congrFun (hp.1 a) i
    simp only [uncurry, ts, st, msk_apply] at this ⊢
    cases ht : top l i <;> simp_all
  rw [run, Measure.map_congr h, Measure.map_fst_prod, measure_univ, one_smul]

/-- Every agreement set of two reports from `F` is a level or contains the last level. -/
def Good (F : Finset V) (z : V → Ω) (l : List Ω) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, Ag sees z a b ∈ l ∨ top l ≤ Ag sees z a b

omit [Countable V] in
lemma Good.tail {F : Finset V} {z : V → Ω} {E : Ω} {l : List Ω}
    (ok : Ok s' (E :: l)) (h : Good (sees := sees) F z (E :: l)) : Good (sees := sees) F z l := by
  intro a ha b hb
  rcases h a ha b hb with h | h
  · rcases List.mem_cons.1 h with h | h
    · exact Or.inr (h ▸ ok.1)
    · exact Or.inl h
  · exact Or.inr (ok.1.trans h)

/-- **The law does not depend on the levels**: two increasing lists of lower sets that both contain
the agreement sets of the reports from `F`, up to the last level, give the members in `F` the same
law. -/
lemma run_unique (hn : Nested s') (he : Injective e) (hκ : NoSig sees κ) (F : Finset V)
    (z : V → Ω) : ∀ (n : ℕ) (l l' : List Ω), l.length + l'.length ≤ n →
      Ok s' l → Ok s' l' → Good (sees := sees) F z l → Good (sees := sees) F z l' →
      top l = top l' → (run sees κ e z l).map F.restrict = (run sees κ e z l').map F.restrict := by
  intro n
  induction n with
  | zero =>
    intro l l' h _ _ _ _ _
    rw [List.length_eq_zero_iff.1 (by omega : l.length = 0),
      List.length_eq_zero_iff.1 (by omega : l'.length = 0)]
  | succ n ih =>
    -- the case where the level below the last one is smaller in the first list
    have half : ∀ E l l', (E :: l).length + (E :: l').length ≤ n + 1 →
        Ok s' (E :: l) → Ok s' (E :: l') → Good (sees := sees) F z (E :: l) →
        Good (sees := sees) F z (E :: l') → top l ≤ top l' →
        (run sees κ e z (E :: l)).map F.restrict = (run sees κ e z (E :: l')).map F.restrict := by
      intro E l l' hlen o o' g g' hle
      simp only [List.length_cons] at hlen
      by_cases hD : top l = top l'
      · rw [run_cons_res, run_cons_res, hD, ih l l' (by omega) o.2.2 o'.2.2 (g.tail o) (g'.tail o') hD]
      have hF : ∀ a ∈ F, ∀ b ∈ F, Agr sees (top l') z a b → Agr sees E z a b := by
        intro a ha b hb hab
        rw [agr_iff] at hab ⊢
        rcases g a ha b hb with h | h
        · rcases List.mem_cons.1 h with h | h
          · exact h.ge
          · exact absurd (le_antisymm hle (hab.trans (run_inv.Ok.le_top o.2.2 h))) hD
        · exact h
      rw [add_level κ he hκ F z o.2.2 hle o'.1 hF, run_cons_res, run_cons_res κ F z E l', top_cons,
        ih (top l' :: l) l' (by simp only [List.length_cons]; omega) ⟨hle, o'.2.2.low, o.2.2⟩ o'.2.2
          ?_ (g'.tail o') rfl]
      intro a ha b hb
      rcases g a ha b hb with h | h
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inr (h ▸ o'.1)
        · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (o'.1.trans h)
    intro l l' hlen o o' g g' ht
    match l, l' with
    | [], [] => rfl
    | E :: l, [] =>
      have : E = top l := le_antisymm ((show E = _ from ht).le.trans fun _ => Bool.false_le _) o.1
      subst this
      rw [run_repeat κ z o.2.2]
      exact ih l [] (by simp at hlen ⊢; omega) o.2.2 trivial (g.tail o) g' ht
    | [], E :: l' =>
      have : E = top l' := le_antisymm ((show _ = E from ht).ge.trans fun _ => Bool.false_le _) o'.1
      subst this
      rw [run_repeat κ z o'.2.2]
      exact ih [] l' (by simp at hlen ⊢; omega) trivial o'.2.2 g (g'.tail o') ht
    | E :: l, E' :: l' =>
      obtain rfl : E = E' := ht
      rcases Low.total hn o.2.2.low o'.2.2.low with h | h
      · exact half E l l' hlen o o' g g' h
      · exact (half E l' l (by omega) o' o g' g h).symm

/-- A step keeps the guesses of the players of the level before. -/
lemma cut_step (F : Finset V) (z : V → Ω) {l : List Ω} (hl : Ok s' l)
    (E : Ω) : (run sees κ e z (E :: l)).map (fun s (a : F) => msk (top l) (s a))
      = (run sees κ e z l).map F.restrict := by
  have mk : Measurable fun (s : V → Ω) (a : F) => msk (top l) (s a) :=
    Measurable.of_eval fun a => (measurable_msk' _).comp (measurable_pi_apply a.1)
  have mE := measurable_ts sees κ e (top l) E z
  have h : ∀ᵐ p ∂(run sees κ e z l).prod unif,
      ((fun (s : V → Ω) (a : F) => msk (top l) (s a)) ∘ uncurry (ts sees κ e (top l) E z)) p
        = (F.restrict ∘ Prod.fst) p := by
    have := Measure.quasiMeasurePreserving_fst.ae (μb := run sees κ e z l)
      (μa := (run sees κ e z l).prod unif) (run_inv κ e z l hl)
    filter_upwards [this] with p hp
    funext a i
    have := congrFun (hp.1 a) i
    simp only [comp_apply, uncurry, ts, st, msk_apply, Finset.restrict] at this ⊢
    cases ht : top l i <;> simp_all
  rw [run, Measure.map_map mk mE, Measure.map_congr h,
    ← Measure.map_map (measurable_res F) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

omit [Countable V] in
/-- Any sets are lower sets when nobody sees a common hat. -/
lemma Ok.weaken : ∀ {l : List Ω}, Ok s' l → Ok (Eq : V → V → Prop) l
  | [], _ => trivial
  | _ :: _, h => ⟨h.1, fun d _ hd h' => (hd d rfl) ▸ h', Ok.weaken h.2.2⟩

/-- **Cutting the last level** `E` down to `E'` gives the same guesses on `E'`, when reports from
`F` that agree on the hats seen by `E'` agree on those seen by `E`. -/
lemma cut_level (he : Injective e) (hκ : NoSig sees κ) (F : Finset V) (z : V → Ω)
    {l : List Ω} (hl : Ok s' l) {E' E : Ω} (h1 : top l ≤ E') (h2 : E' ≤ E)
    (hF : ∀ a ∈ F, ∀ b ∈ F, Agr sees E' z a b → Agr sees E z a b) :
    (run sees κ e z (E :: l)).map (fun s (a : F) => msk E' (s a))
      = (run sees κ e z (E' :: l)).map F.restrict := by
  have m : Measurable fun (t : F → Ω) (a : F) => msk E' (t a) :=
    Measurable.of_eval fun a => (measurable_msk' E').comp (measurable_pi_apply a)
  have := congrArg (Measure.map fun (t : F → Ω) (a : F) => msk E' (t a))
    (add_level κ he hκ F z hl h1 h2 hF)
  rw [Measure.map_map m (measurable_res F), Measure.map_map m (measurable_res F)] at this
  exact this.trans (cut_step κ F z (s' := Eq) (l := E' :: l)
    ⟨h1, fun d _ hd h' => (hd d rfl) ▸ h', hl.weaken⟩ E)

end Unique

section Choice

variable {V : Type*} {sees s' : V → V → Prop}

local notation "Ω" => V → Bool

/-! ## The levels for finitely many players -/

variable (sees) in
/-- How many agreement sets of pairs from `F` miss `d`. -/
noncomputable def cnt (F : Finset V) (z : V → Ω) (d : V) : ℕ :=
  ((F ×ˢ F).filter fun p => ¬ Ag sees z p.1 p.2 d = true).card

variable (sees) in
/-- The players missed by at most `n` agreement sets. -/
noncomputable def lev (F : Finset V) (z : V → Ω) (n : ℕ) : Ω := fun d =>
  decide (cnt sees F z d ≤ n)

variable (sees) in
/-- The first `n` levels, the largest first. -/
noncomputable def Lv (F : Finset V) (z : V → Ω) : ℕ → List Ω
  | 0 => []
  | n + 1 => lev sees F z n :: Lv F z n

variable (sees) in
/-- All levels: they end with the set of all players. -/
noncomputable def levels (F : Finset V) (z : V → Ω) : List Ω :=
  Lv sees F z ((F ×ˢ F).card + 1)

lemma ok_Lv (F : Finset V) (z : V → Ω) (hL : ∀ a b, Low s' (Ag sees z a b)) :
    ∀ n, Ok s' (Lv sees F z n)
  | 0 => trivial
  | n + 1 => by
    refine ⟨?_, fun d d' h hd => ?_, ok_Lv F z hL n⟩
    · cases n with
      | zero => exact fun _ => Bool.false_le _
      | succ n => exact fun d => Bool.le_iff_imp.2 fun h =>
          decide_eq_true ((of_decide_eq_true h).trans n.le_succ)
    · refine decide_eq_true (le_trans (Finset.card_le_card fun p hp => ?_) (of_decide_eq_true hd))
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, fun H => hp.2 (hL p.1 p.2 d d' h H)⟩

lemma ok_levels (F : Finset V) (z : V → Ω) (hL : ∀ a b, Low s' (Ag sees z a b)) :
    Ok s' (levels sees F z) := ok_Lv F z hL _

lemma top_levels (F : Finset V) (z : V → Ω) : top (levels sees F z) = fun _ => true :=
  funext fun _ => decide_eq_true (Finset.card_filter_le _ _)

lemma mem_Lv (F : Finset V) (z : V → Ω) {i : ℕ} : ∀ {n}, i < n → lev sees F z i ∈ Lv sees F z n
  | n + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact List.mem_cons_of_mem _ (mem_Lv F z h)
    · exact List.mem_cons_self

/-- Every agreement set of two reports from `F` is a level. -/
lemma Ag_mem (hn : Nested s') (F : Finset V) (z : V → Ω)
    (hL : ∀ a b, Low s' (Ag sees z a b)) {a b : V} (ha : a ∈ F)
    (hb : b ∈ F) : Ag sees z a b ∈ levels sees F z := by
  let S := (F ×ˢ F).filter fun q => ¬ Ag sees z a b ≤ Ag sees z q.1 q.2
  have hS : S.card < (F ×ˢ F).card + 1 := Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  have : Ag sees z a b = lev sees F z S.card := by
    funext d
    cases hd : Ag sees z a b d
    · refine (decide_eq_false (not_le.2 (Finset.card_lt_card ?_))).symm
      refine Finset.ssubset_iff_of_subset (fun q hq => ?_) |>.2 ⟨(a, b), ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
        have := ((hL a b).total hn (hL q.1 q.2)).resolve_left h2
        exact Finset.mem_filter.2 ⟨h1, fun h => by
          simpa [hd] using Bool.le_iff_imp.1 (this d) h⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, by simp [hd]⟩
      · exact fun h => (Finset.mem_filter.1 h).2 le_rfl
    · refine (decide_eq_true (Finset.card_le_card fun q hq => ?_)).symm
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_filter.2 ⟨h1, fun h => h2 (Bool.le_iff_imp.1 (h d) hd)⟩
  rw [this]
  exact mem_Lv F z hS

lemma levels_congr (F : Finset V) {z z' : V → Ω}
    (h : ∀ a ∈ F, ∀ b ∈ F, Ag sees z a b = Ag sees z' a b) :
    levels sees F z = levels sees F z' := by
  have h1 : ∀ d, cnt sees F z d = cnt sees F z' d := fun d => by
    refine congrArg Finset.card (Finset.filter_congr fun p hp => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [h _ h1 _ h2]
  have h2 : ∀ n, Lv sees F z n = Lv sees F z' n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have : lev sees F z n = lev sees F z' n := funext fun d => by rw [lev, lev, h1]
      rw [Lv, Lv, ih, this]
  exact h2 _

/-! ## Measurability in the reports -/

variable [Countable V]

lemma measurable_Ag (a b d : V) : Measurable fun z : V → Ω => Ag sees z a b d := by
  refine measurable_to_bool ?_
  have : (fun z : V → Ω => Ag sees z a b d) ⁻¹' {true}
      = ⋂ i, ⋂ (_ : sees d i), {z | z a i = z b i} := by
    ext z; simp [Ag]
  rw [this]
  exact .iInter fun i => .iInter fun _ => measurableSet_eq_fun (by fun_prop) (by fun_prop)

lemma measurable_lev (F : Finset V) (n : ℕ) : Measurable fun z => lev sees F z n := by
  refine Measurable.of_eval fun d => ?_
  have : Measurable fun z => cnt sees F z d := by
    simp only [cnt, Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun p _ => ?_
    exact (Measurable.of_discrete (f := fun b : Bool => if ¬ b = true then 1 else 0)).comp
      (measurable_Ag p.1 p.2 d)
  exact (Measurable.of_discrete (f := fun k : ℕ => decide (k ≤ n))).comp this

end Choice

end R8.H8F.Tuple

#print axioms R8.H8F.Tuple.run_marg
#print axioms R8.H8F.Tuple.run_inv
#print axioms R8.H8F.Tuple.run_unique
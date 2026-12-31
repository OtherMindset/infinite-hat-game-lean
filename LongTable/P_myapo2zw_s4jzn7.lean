import LongTable.P_myaplkt7_dmbmot
import LongTable.P_myao051j_2yh78e

/-!
# Extending no-signalling Markov kernels to boxes that are measurable in the reports

Countably many players. `fbox` is a box for a finite set of players: sample the tuple of guesses for
the reports; each player answers with its own entry of its own member. These boxes are consistent,
no-signalling, measurable, and return the model on true reports. Their limit is the box.
-/

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical unitInterval

namespace R8.H8F.Cored

open R8.H8D.Count R8.H8F.Tuple

variable {V : Type*} [Countable V] {sees s' : V → V → Prop}

local notation "Ω" => V → Bool

lemma measurable_top (F : Finset V) : ∀ n, Measurable fun z => top (Lv sees F z n)
  | 0 => measurable_const
  | n + 1 => measurable_lev F n

lemma measurable_key (e : V → ℕ) (F : Finset V) (n : ℕ) (a : V) :
    Measurable fun z => key sees e (lev sees F z n) z a := by
  refine measurable_find _ fun k => ?_
  have : {z : V → Ω | ∃ b, e b = k ∧ Agr sees (lev sees F z n) z b a}
      = ⋃ b, ⋃ (_ : e b = k), {z | msk (view sees (lev sees F z n)) (z b)
        = msk (view sees (lev sees F z n)) (z a)} := by
    ext z; simp [Agr]
  rw [this]
  have m : ∀ b, Measurable fun z : V → Ω => msk (view sees (lev sees F z n)) (z b) := fun b =>
    measurable_msk.comp (((measurable_view sees).comp (measurable_lev F n)).prodMk
      (measurable_pi_apply b))
  exact .iUnion fun b => .iUnion fun _ => measurableSet_eq_fun (m b) (m a)

variable (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ]

lemma measurable_run (e : V → ℕ) (F : Finset V) :
    ∀ n, Measurable fun z => run sees κ e z (Lv sees F z n)
  | 0 => measurable_const
  | n + 1 => by
    let K : Kernel (V → Ω) (V → Ω) := ⟨_, measurable_run e F n⟩
    have hK : IsMarkovKernel K := ⟨fun z => run_prob sees κ e z _⟩
    let G : (V → Ω) → (V → Ω) × (ℕ → I) → V → Ω := fun z p =>
      ts sees κ e (top (Lv sees F z n)) (lev sees F z n) z p.1 p.2
    have mG : Measurable (uncurry G) := by
      refine Measurable.of_eval fun a => ?_
      have ev : Measurable fun q : (ℕ → I) × ℕ => q.1 q.2 :=
        measurable_from_prod_countable_left fun k => measurable_pi_apply k
      have mk := (measurable_key (sees := sees) e F n a).comp
        (by fun_prop : Measurable fun q : (V → Ω) × (V → Ω) × (ℕ → I) => q.1)
      have mu : Measurable fun q : (V → Ω) × (V → Ω) × (ℕ → I) =>
          q.2.2 (key sees e (lev sees F q.1 n) q.1 a) :=
        ev.comp ((measurable_snd.comp measurable_snd).prodMk mk)
      exact (measurable_st sees κ).comp (((measurable_top F n).comp measurable_fst).prodMk
        (((measurable_lev F n).comp measurable_fst).prodMk
          (((measurable_pi_apply a).comp measurable_fst).prodMk
            (((measurable_pi_apply a).comp (measurable_fst.comp measurable_snd)).prodMk mu))))
    have : (fun z => run sees κ e z (Lv sees F z (n + 1))) = pk (K ×ₖ Kernel.const _ unif) G := by
      funext z
      rw [pk_apply _ mG, Kernel.prod_apply, Kernel.const_apply]
      rfl
    rw [this]
    exact Kernel.measurable _

/-! ## The box for finitely many players -/

variable (sees) in
/-- The colouring used for each player: the reported colours of the seen hats in `C`, and outside
`C`, where no hat is seen twice, one colouring glued from all reports. -/
noncomputable def rep (C : V → Prop) (y : V → Ω) : V → Ω := fun a i =>
  if C i then decide (sees a i) && y a i else glue sees y i

variable (sees) in
/-- Every player answers with its own entry of its own tuple member. -/
noncomputable def fbox (C : V → Prop) (e : V → ℕ) (F : Finset V) (y : V → Ω) :
    Measure Ω :=
  (run sees κ e (rep sees C y) (levels sees F (rep sees C y))).map fun s a => s a a

omit [Countable V] in
lemma measurable_diag : Measurable fun (s : V → Ω) a => s a a := by fun_prop

instance (C : V → Prop) (e : V → ℕ) (F : Finset V) (y : V → Ω) :
    IsProbabilityMeasure (fbox sees κ C e F y) := prob_map _ measurable_diag

lemma measurable_fbox (C : V → Prop) (e : V → ℕ) (F : Finset V) :
    Measurable (fbox sees κ C e F) := by
  have : Measurable (rep sees C) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun i => ?_
    by_cases hi : C i
    · simp only [rep, ite_eq_left hi]
      exact (Measurable.of_discrete (f := fun b : Bool => decide (sees a i) && b)).comp
        (by fun_prop : Measurable fun y : V → Ω => y a i)
    · simp only [rep, ite_eq_right hi]
      exact (measurable_pi_apply i).comp (measurable_glue sees)
  have m : Measurable fun y => run sees κ e (rep sees C y) (levels sees F (rep sees C y)) :=
    (measurable_run κ e F ((F ×ˢ F).card + 1)).comp this
  exact (Measure.measurable_map _ measurable_diag).comp m

omit [Countable V] in
lemma map_diag (F : Finset V) (M : Measure (V → Ω)) :
    (M.map fun s a => s a a).map F.restrict
      = (M.map F.restrict).map fun (t : F → Ω) a => t a a := by
  have m : Measurable fun (t : F → Ω) (a : F) => t a a := by fun_prop
  rw [Measure.map_map (measurable_restr F) measurable_diag, Measure.map_map m (measurable_res F)]
  rfl

/-- `C` is a core for `sees`: the condition inside `Cored`. -/
def IsCore (sees : V → V → Prop) (C : V → Prop) : Prop :=
  (∀ k, (∀ i, sees k i → C i) ∨ (∀ i, C i → sees k i)) ∧
  (∀ k l, (∀ i, sees k i → C i) → (∀ i, sees l i → C i) →
    (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i)) ∧
  (∀ k l, k ≠ l → ¬ (∀ i, sees k i → C i) → ¬ (∀ i, sees l i → C i) →
    ∀ i, sees k i → sees l i → C i)

variable {κ} {e : V → ℕ} {C : V → Prop}

section Core

omit [Countable V]

/-- `d` sees the hat `i`, which is in `C`. -/
abbrev inC (sees : V → V → Prop) (C : V → Prop) (d i : V) : Prop := sees d i ∧ C i

lemma IsCore.nested (hC : IsCore sees C) : Nested (inC sees C) := by
  intro k l
  rcases hC.1 k with hk | hk
  · rcases hC.1 l with hl | hl
    · exact (hC.2.1 k l hk hl).imp (fun h i hi => ⟨h i hi.1, hi.2⟩) fun h i hi => ⟨h i hi.1, hi.2⟩
    · exact Or.inl fun i hi => ⟨hl i hi.2, hi.2⟩
  · exact Or.inr fun i hi => ⟨hk i hi.2, hi.2⟩

lemma IsCore.glue_eq (hC : IsCore sees C) (y : V → Ω) {j i : V} (hj : sees j i)
    (hi : ¬ C i) : glue sees y i = y j i := by
  have ex : ∃ j, sees j i := ⟨j, hj⟩
  have : ex.choose = j := by
    by_contra ne
    exact hi (hC.2.2 _ _ ne (fun h => hi (h i ex.choose_spec)) (fun h => hi (h i hj)) i
      ex.choose_spec hj)
  simp only [glue, dite_eq_left ex, this]

lemma low_rep (y : V → Ω) (a b : V) :
    Low (inC sees C) (Ag sees (rep sees C y) a b) := by
  intro d d' h hd
  refine decide_eq_true fun i hi => ?_
  by_cases hc : C i
  · exact of_decide_eq_true hd i (h i ⟨hi, hc⟩).1
  · simp [rep, hc]

variable (sees C) in
/-- The players who do not see all of `C`. -/
noncomputable def inner : Ω := fun d => decide (¬ ∀ i, C i → sees d i)

lemma low_inner : Low (inC sees C) (inner sees C) := fun _ _ h hd =>
  decide_eq_true fun H => of_decide_eq_true hd fun i hi => (h i ⟨H i hi, hi⟩).1

/-- A lower set with a player who sees all of `C` is everything. -/
lemma low_all {B : Ω} (hB : Low (inC sees C) B) {d : V} (hd : B d = true)
    (h : ∀ i, C i → sees d i) (d' : V) : B d' = true :=
  hB d' d (fun i hi => ⟨h i hi.2, hi.2⟩) hd

/-- The part of a list of levels inside `U`. -/
noncomputable def cut (U : Ω) : List Ω → List Ω
  | [] => []
  | E :: l => if E ≤ U then E :: l else cut U l

lemma cut_spec (U : Ω) : ∀ {l}, Ok s' l →
    Ok s' (cut U l) ∧ top (cut U l) ≤ U ∧ ∀ A ∈ l, A ≤ U → A ∈ cut U l
  | [], _ => ⟨trivial, fun _ => Bool.false_le _, fun _ h => absurd h List.not_mem_nil⟩
  | E :: l, h => by
    by_cases hE : E ≤ U
    · rw [cut, ite_eq_left hE]; exact ⟨h, hE, fun A hA _ => hA⟩
    · rw [cut, ite_eq_right hE]
      obtain ⟨h1, h2, h3⟩ := cut_spec U h.2.2
      refine ⟨h1, h2, fun A hA hU => h3 A ?_ hU⟩
      exact (List.mem_cons.1 hA).resolve_left fun h => hE (h ▸ hU)

end Core

/-- The guesses of `F` can be sampled through levels that see only `C` and what `F` sees. -/
lemma short_levels (hC : IsCore sees C) (he : Injective e) (hκ : NoSig sees κ) (F : Finset V)
    (y0 : V → Ω) : ∃ (U : Ω) (M : List Ω), (∀ a ∈ F, U a = true) ∧
      (∀ E ∈ M, ∀ i, view sees E i = true → C i ∨ ∃ j ∈ F, sees j i) ∧
      ∀ y, levels sees F (rep sees C y) = levels sees F (rep sees C y0) →
        (run sees κ e (rep sees C y) (levels sees F (rep sees C y))).map (fun s (a : F) => msk U (s a))
          = (run sees κ e (rep sees C y) M).map F.restrict := by
  set D := inner sees C
  obtain ⟨L, hy0⟩ : ∃ L, levels sees F (rep sees C y0) = L := ⟨_, rfl⟩
  rw [hy0]
  have Dc : ∀ d, D d = true → ∀ i, sees d i → C i := fun d hd =>
    (hC.1 d).resolve_right (of_decide_eq_true hd)
  let L0 := cut D L
  have vD : ∀ {E : Ω}, E ≤ D → ∀ i, view sees E i = true → C i := fun hE i hi => by
    obtain ⟨d, hd, hs⟩ := of_decide_eq_true hi
    exact Dc d (Bool.le_iff_imp.1 (hE d) hd) i hs
  have main : ∀ y, levels sees F (rep sees C y) = L →
      Ok (inC sees C) (D :: L0) ∧
      (run sees κ e (rep sees C y) L).map F.restrict
        = (run sees κ e (rep sees C y) ((fun _ => true) :: D :: L0)).map F.restrict := by
    intro y hy
    have hL := low_rep (sees := sees) (C := C) y
    have ok : Ok (inC sees C) L := hy ▸ ok_levels F _ hL
    obtain ⟨c1, c2, c3⟩ := cut_spec D ok
    have ok' : Ok (inC sees C) (D :: L0) := ⟨c2, low_inner, c1⟩
    refine ⟨ok', run_unique κ hC.nested he hκ F _ _ _ _ le_rfl ok
      ⟨fun _ => Bool.le_true _, fun _ _ _ _ => rfl, ok'⟩
      (fun a ha b hb => Or.inl (hy ▸ Ag_mem hC.nested F _ hL ha hb)) (fun a ha b hb => ?_)
      (hy ▸ top_levels F _)⟩
    by_cases hA : Ag sees (rep sees C y) a b ≤ D
    · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (c3 _ (hy ▸ Ag_mem hC.nested F _ hL ha hb) hA)))
    · refine Or.inr fun d' => ?_
      simp only [Pi.le_def, not_forall, Bool.le_iff_imp] at hA
      obtain ⟨d, hd, hd'⟩ := hA
      have : ∀ i, C i → sees d i := by
        by_contra h; exact hd' (decide_eq_true h)
      exact Bool.le_iff_imp.2 fun _ => low_all (hL a b) hd this d'
  have mU : ∀ U : Ω, Measurable fun (t : F → Ω) (a : F) => msk U (t a) := by fun_prop
  have toU : ∀ (U : Ω) y, levels sees F (rep sees C y) = L →
      (run sees κ e (rep sees C y) L).map (fun s (a : F) => msk U (s a))
        = (run sees κ e (rep sees C y) ((fun _ => true) :: D :: L0)).map
          (fun s (a : F) => msk U (s a)) := by
    intro U y hy
    have := congrArg (Measure.map fun (t : F → Ω) (a : F) => msk U (t a)) (main y hy).2
    rwa [Measure.map_map (mU U) (measurable_res F), Measure.map_map (mU U) (measurable_res F)]
      at this
  have inL0 : ∀ y, levels sees F (rep sees C y) = L → ∀ E ∈ L0, E ≤ D := fun y hy E hE =>
    (run_inv.Ok.le_top (main y hy).1.2.2 hE).trans (main y hy).1.1
  by_cases hO : ∃ o ∈ F, ∀ i, C i → sees o i
  · obtain ⟨o, ho, hoC⟩ := hO
    let E' : Ω := fun d => D d || decide (d ∈ F)
    have hDE : D ≤ E' := fun d => Bool.le_iff_imp.2 fun h => by simp [E', h]
    refine ⟨E', E' :: D :: L0, fun a ha => by simp [E', ha], fun E hE i hi => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hE with rfl | hE
      · obtain ⟨d, hd, hs⟩ := of_decide_eq_true hi
        rcases Bool.or_eq_true_iff.1 hd with h | h
        · exact Or.inl (Dc d h i hs)
        · exact Or.inr ⟨d, of_decide_eq_true h, hs⟩
      · exact Or.inl ((List.mem_cons.1 hE).elim (fun h => vD h.le i hi) fun h =>
          vD (inL0 y0 hy0 E h) i hi)
    · rw [hy, toU E' y hy]
      refine cut_level κ he hκ F _ (main y hy).1 hDE (fun _ => Bool.le_true _) fun a _ b _ h => ?_
      rw [agr_iff] at h ⊢
      have hAo : Ag sees (rep sees C y) a b o = true :=
        Bool.le_iff_imp.1 (h o) (by simp [E', ho])
      exact fun d => Bool.le_iff_imp.2 fun _ => low_all (low_rep y a b) hAo hoC d
  · refine ⟨D, D :: L0, fun a ha => decide_eq_true fun h => hO ⟨a, ha, h⟩, fun E hE i hi => ?_,
      fun y hy => ?_⟩
    · exact Or.inl ((List.mem_cons.1 hE).elim (fun h => vD h.le i hi) fun h =>
        vD (inL0 y0 hy0 E h) i hi)
    · rw [hy, toU D y hy]
      exact cut_step κ F _ (main y hy).1 _

/-- The boxes for larger and larger finite sets are consistent. -/
lemma fbox_consistent (hC : IsCore sees C) (he : Injective e) (hκ : NoSig sees κ) {F F' : Finset V}
    (h : F ⊆ F') (y : V → Ω) :
    (fbox sees κ C e F y).map F.restrict = (fbox sees κ C e F' y).map F.restrict := by
  have hL := low_rep (sees := sees) (C := C) y
  rw [fbox, fbox, map_diag, map_diag, run_unique κ hC.nested he hκ F _ _ _ _ le_rfl
    (ok_levels F _ hL) (ok_levels F' _ hL) (fun a ha b hb => Or.inl (Ag_mem hC.nested F _ hL ha hb))
    (fun a ha b hb => Or.inl (Ag_mem hC.nested F' _ hL (h ha) (h hb)))
    ((top_levels F _).trans (top_levels F' _).symm)]

/-- The answers of `F` depend only on what `F` is told about the hats it sees. -/
lemma fbox_noSig (hC : IsCore sees C) (he : Injective e) (hκ : NoSig sees κ) {F : Finset V}
    {y y' : V → Ω} (h : ∀ j ∈ F, ∀ i, sees j i → y j i = y' j i) :
    (fbox sees κ C e F y).map F.restrict = (fbox sees κ C e F y').map F.restrict := by
  have hin : ∀ a ∈ F, ∀ i, C i → rep sees C y a i = rep sees C y' a i := fun a ha i hc => by
    by_cases hi : sees a i <;> simp [rep, hi, hc, h a ha i]
  have hlev : levels sees F (rep sees C y') = levels sees F (rep sees C y) := by
    refine levels_congr F fun a ha b hb => funext fun d => decide_eq_decide.2 <|
      forall_congr' fun i => forall_congr' fun _ => ?_
    by_cases hc : C i
    · rw [hin a ha i hc, hin b hb i hc]
    · simp [rep, hc]
  obtain ⟨U, M, hU, hM, hrun⟩ := short_levels hC he hκ F y
  have mU : Measurable fun (s : V → Ω) (a : F) => msk U (s a) := by fun_prop
  have md : Measurable fun (t : F → Ω) (a : F) => t a a := by fun_prop
  have dg : ∀ N : Measure (V → Ω), (N.map fun s a => s a a).map F.restrict
      = (N.map fun s (a : F) => msk U (s a)).map fun (t : F → Ω) (a : F) => t a a := by
    intro N
    rw [Measure.map_map (measurable_restr F) measurable_diag, Measure.map_map md mU]
    congr 1
    funext s a
    simp [hU a a.2]
  rw [fbox, fbox, dg, dg, hrun y rfl, hrun y' hlev, run_congr κ he F M fun E hE a ha => ?_]
  funext i
  simp only [msk_apply]
  cases hv : view sees E i
  · rfl
  by_cases hc : C i
  · rw [hin a ha i hc]
  · obtain ⟨j, hj, hs⟩ := (hM E hE i hv).resolve_left hc
    simp only [rep, ite_eq_right hc, hC.glue_eq y hs hc, hC.glue_eq y' hs hc, h j hj i hs]

omit [Countable V] in
lemma exists_max (hn : Nested s') {F : Finset V} (hF : F.Nonempty) :
    ∃ m ∈ F, ∀ a ∈ F, ∀ i, s' a i → s' m i := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s _ _ ih =>
    obtain ⟨m, hm, h⟩ := ih
    rcases hn a m with ha | ha
    · exact ⟨m, by simp [hm], fun b hb => (Finset.mem_cons.1 hb).elim (fun e => e ▸ ha) (h b)⟩
    · exact ⟨a, by simp, fun b hb => (Finset.mem_cons.1 hb).elim (fun e => e ▸ fun _ h => h)
        fun hb i hi => ha i (h b hb i hi)⟩

/-- On true reports the box for `F` returns the model on `F`. -/
lemma fbox_true (hC : IsCore sees C) (hκ : NoSig sees κ) (F : Finset V) (x : Ω) :
    (fbox sees κ C e F fun _ => x).map F.restrict = (κ x).map F.restrict := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact (map_restrict_eq_iff _ _ _).2 fun g => by simp [cyl]
  obtain ⟨m, hm, hmax⟩ := exists_max hC.nested hF
  have hL := low_rep (sees := sees) (C := C) fun _ => x
  set z := rep sees C fun _ => x with hz
  have ok := ok_levels F z hL
  have mm : Measurable fun s : V → Ω => s m := measurable_pi_apply m
  have h1 : (fbox sees κ C e F fun _ => x).map F.restrict
      = ((run sees κ e z (levels sees F z)).map fun s => s m).map F.restrict := by
    rw [fbox, Measure.map_map (measurable_restr F) measurable_diag,
      Measure.map_map (measurable_restr F) mm]
    refine Measure.map_congr ?_
    filter_upwards [run_inv κ e z _ ok] with s hs
    funext a
    have := congrFun (hs.2 a m _ (List.mem_cons_of_mem _ (Ag_mem hC.nested F z hL a.2 hm))
      ((agr_iff _ _ _ _).2 le_rfl)) a
    have ha : Ag sees z a m a = true := decide_eq_true fun i hi => by
      by_cases hc : C i
      · simp [hz, rep, hi, hc, (hmax a a.2 i ⟨hi, hc⟩).1]
      · simp [hz, rep, hc]
    simpa [ha] using this
  rw [h1, run_marg κ e hκ z m _ ok]
  have hid : msk (fun _ : V => true) = id := by funext g i; simp
  rw [top_levels, nu, hid, Measure.map_id]
  refine hκ F _ _ fun j hj i hi => ?_
  have hv : view sees (fun _ => true) i = true := decide_eq_true ⟨j, rfl, hi⟩
  by_cases hc : C i
  · simp [hv, hz, rep, hc, (hmax j hj i ⟨hi, hc⟩).1]
  · simp [hv, hz, rep, hc, hC.glue_eq (fun _ => x) hi hc]

/-! ## The limit -/

/-- The finite boxes have a limit, by compactness of the space of probability laws. -/
lemma exists_limit (hC : IsCore sees C) (he : Injective e) (hκ : NoSig sees κ) (y : V → Ω) :
    ∃ P : ProbabilityMeasure Ω, ∀ F : Finset V,
      (P : Measure Ω).map F.restrict = (fbox sees κ C e F y).map F.restrict := by
  let T : Finset V → Set (ProbabilityMeasure Ω) := fun F =>
    {P | ∀ g, (P : Measure Ω) (cyl F g) = fbox sees κ C e F y (cyl F g)}
  have T_iff : ∀ F P, P ∈ T F ↔
      (P : Measure Ω).map F.restrict = (fbox sees κ C e F y).map F.restrict := fun F P =>
    (map_restrict_eq_iff F _ _).symm
  have cl : ∀ F, IsClosed (T F) := fun F => by
    have : T F = ⋂ g, {P : ProbabilityMeasure Ω |
        (P : Measure Ω) (cyl F g) = fbox sees κ C e F y (cyl F g)} := by ext P; simp [T]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq ((R8.H8D.Family.continuous_cyl y F g).comp
      (continuous_pi fun _ => continuous_id)) continuous_const
  have res : ∀ {F F' : Finset V} (h : F ⊆ F') {μ ν : Measure Ω},
      μ.map F'.restrict = ν.map F'.restrict → μ.map F.restrict = ν.map F.restrict := by
    intro F F' h μ ν H
    have m : Measurable (Finset.restrict₂ (π := fun _ => Bool) h) := by fun_prop
    have := congrArg (Measure.map (Finset.restrict₂ (π := fun _ => Bool) h)) H
    rwa [Measure.map_map m (measurable_restr F'), Measure.map_map m (measurable_restr F')] at this
  have mono : ∀ F F', F ⊆ F' → T F' ⊆ T F := fun F F' h P hP => (T_iff F P).2 <|
    (res h ((T_iff F' P).1 hP)).trans (fbox_consistent hC he hκ h y).symm
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
    (fun F F' => ⟨F ∪ F', mono _ _ Finset.subset_union_left, mono _ _ Finset.subset_union_right⟩)
    (fun F => ⟨⟨fbox sees κ C e F y, inferInstance⟩, (T_iff F _).2 rfl⟩)
    (fun F => (cl F).isCompact) cl
  exact ⟨P, fun F => (T_iff F P).1 (Set.mem_iInter.1 hP F)⟩

/-- **Cored views: every no-signalling Markov kernel on true colourings is extended by a
no-signalling Markov kernel on reports.** Countably many players. -/
theorem kernel_extends_of_cored (h : Cored sees) (κ : Kernel (V → Bool) (V → Bool))
    [IsMarkovKernel κ] (hκ : NoSig sees κ) :
    ∃ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β ∧ Extends sees β κ := by
  obtain ⟨C, hC⟩ := h
  replace hC : IsCore sees C := hC
  obtain ⟨e, he⟩ := exists_injective_nat V
  choose P hP using exists_limit (e := e) hC he hκ
  have mP : Measurable fun y => (P y : Measure (V → Bool)) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_measurableCylinders (α := fun _ : V => Bool)).symm
      isPiSystem_measurableCylinders fun S hS => ?_
    obtain ⟨F, S', hS', rfl⟩ := (mem_measurableCylinders S).1 hS
    have : ∀ y, (P y : Measure (V → Bool)) (cylinder F S') = fbox sees κ C e F y (cylinder F S') := by
      intro y
      have := congrFun (congrArg DFunLike.coe (hP y F)) S'
      rwa [Measure.map_apply (measurable_restr F) hS', Measure.map_apply (measurable_restr F) hS']
        at this
    simp only [this]
    exact (Measure.measurable_coe (hS'.cylinder F)).comp (measurable_fbox κ C e F)
  refine ⟨⟨_, mP⟩, ⟨fun y => (P y).2⟩, fun y => (P y).2, fun F y y' h => ?_, fun x => ?_⟩
  · exact (hP y F).trans ((fbox_noSig hC he hκ h).trans (hP y' F).symm)
  · have : IsProbabilityMeasure (κ x) := inferInstance
    exact ext_restrict (μ := (P fun _ => x : Measure (V → Bool))) fun F =>
      (hP _ F).trans (fbox_true hC hκ F x)

/-- **Nested views**: countably many players, the views of any two of them comparable. Every
no-signalling Markov kernel on true colourings is extended by a no-signalling Markov kernel on
reports. -/
theorem kernel_extends_of_nested
    (hn : ∀ k l, (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i))
    (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] (hκ : NoSig sees κ) :
    ∃ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β ∧ Extends sees β κ :=
  kernel_extends_of_cored ⟨fun _ => True, fun _ => Or.inl fun _ _ => trivial, fun k l _ _ => hn k l,
    fun _ _ _ h => absurd (fun _ _ => trivial) h⟩ κ hκ

/-- **The criterion for Markov kernels**, countably many players: every no-signalling Markov kernel
on true colourings is extended by a no-signalling Markov kernel on reports if and only if neither
of the patterns `ObsA`, `ObsB` occurs. -/
theorem kernel_extendable_iff (sees : V → V → Prop) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      ∃ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β ∧ Extends sees β κ) ↔
    ¬ ObsA sees ∧ ¬ ObsB sees := by
  refine ⟨fun H => not_or.1 fun h => ?_, fun h κ _ hκ => ?_⟩
  · obtain ⟨κ, m, n, hn⟩ := exists_kernel_without_box h
    obtain ⟨β, -, hβ⟩ := H κ m n
    exact hn β hβ
  · rcases (no_obstruction_iff sees).1 h with h | h
    · exact kernel_extends_of_apart h κ hκ
    · exact kernel_extends_of_cored h κ hκ

/-! ## The infinite hat game -/

/-- **The infinite hat game**: players `0, 1, 2, ...`, player `j` sees every later hat. Every
no-signalling Markov kernel on true colourings is extended by a no-signalling Markov kernel on
reports. -/
theorem chain_kernel_extends (κ : Kernel (ℕ → Bool) (ℕ → Bool)) [IsMarkovKernel κ]
    (hκ : NoSig (fun j i : ℕ => j < i) κ) :
    ∃ β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool), IsMarkovKernel β ∧
      Extends (fun j i : ℕ => j < i) β κ :=
  kernel_extends_of_nested (fun k l => (le_total k l).symm.imp (fun h _ hi => h.trans_lt hi)
    fun h _ hi => h.trans_lt hi) κ hκ

/-- Every player answers the colour of the next hat. -/
noncomputable def copyNext : Kernel (ℕ → Bool) (ℕ → Bool) :=
  Kernel.deterministic (fun x j => x (j + 1)) (by fun_prop)

instance : IsMarkovKernel copyNext := by unfold copyNext; infer_instance

lemma copyNext_noSig : NoSig (fun j i : ℕ => j < i) copyNext := by
  intro F x y h
  rw [copyNext, Kernel.deterministic_apply, Kernel.deterministic_apply,
    Measure.map_dirac' (measurable_restr F), Measure.map_dirac' (measurable_restr F)]
  congr 1
  funext j
  exact h j j.2 _ (Nat.lt_succ_self _)

/-- The hypotheses of `chain_kernel_extends` hold for a kernel. -/
theorem chain_kernel_extends_nonvacuous : ∃ κ : Kernel (ℕ → Bool) (ℕ → Bool),
    IsMarkovKernel κ ∧ NoSig (fun j i : ℕ => j < i) κ := ⟨copyNext, inferInstance, copyNext_noSig⟩

/-- The kernel "answer the colour of the next hat" is extended by a Markov kernel on reports. -/
theorem chain_kernel_extends_instance : ∃ β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool), IsMarkovKernel β ∧
    Extends (fun j i : ℕ => j < i) β copyNext := chain_kernel_extends copyNext copyNext_noSig

/-- The criterion fails for the relation `seesEx` on infinitely many players. -/
theorem kernel_extendable_iff_instance : ¬ ∀ κ : Kernel (ℕ → Bool) (ℕ → Bool), IsMarkovKernel κ →
    NoSig seesEx κ → ∃ β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool), IsMarkovKernel β ∧
      Extends seesEx β κ := fun H =>
  ((kernel_extendable_iff seesEx).1 H).1 ⟨0, 1, 2, 2, 0, by decide, by simp [seesEx],
    by simp [seesEx], by simp [seesEx], by simp [seesEx], by simp [seesEx], by simp [seesEx]⟩

end R8.H8F.Cored

#print axioms R8.H8F.Cored.kernel_extends_of_cored
#print axioms R8.H8F.Cored.kernel_extends_of_nested
#print axioms R8.H8F.Cored.kernel_extendable_iff
#print axioms R8.H8F.Cored.chain_kernel_extends
#print axioms R8.H8F.Cored.chain_kernel_extends_nonvacuous
#print axioms R8.H8F.Cored.chain_kernel_extends_instance
#print axioms R8.H8F.Cored.kernel_extendable_iff_instance
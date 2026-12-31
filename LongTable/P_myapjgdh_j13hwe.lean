import LongTable.P_myany8zn_wxdjxa
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.ProductMeasure

/-!
# One tuple of guesses for many reports, I: a single step of the sampling

`κ` is a no-signalling Markov kernel on true colourings (`NoSig sees κ`), for countably many
players. For a family of colourings `z a` (one for each player `a`) a tuple of guesses, one guess
of all players for each `a`, is sampled level by level. A level is a set of players.
`st sees κ B E x` turns guesses of `B` into guesses of `E` for the colouring `x`, with one uniform
variable: it represents the conditional law of the guesses of `E` given those of `B`.

* `st_law`: a step turns the law on `B` into the law on `E`.
* `st_st`: two steps have the law of one, for almost every start.
* `ts`: a step for the whole tuple; members whose colourings agree on the hats seen by `E` use the
  same uniform variable, the others use independent ones.
-/

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical unitInterval

namespace R8.H8F.Tuple

open R8.H8D.Count

/-! ## Kernels written with a random variable -/

section Pk
variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

lemma prob_map (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

/-- The kernel `a ↦ law of f a b` when `b` has law `K a`. -/
noncomputable def pk (K : Kernel α β) (f : α → β → γ) : Kernel α γ :=
  (Kernel.id ×ₖ K).map (uncurry f)

instance (K : Kernel α β) [IsMarkovKernel K] (f : α → β → γ) [h : Fact (Measurable (uncurry f))] :
    IsMarkovKernel (pk K f) := Kernel.IsMarkovKernel.map _ h.out

lemma pk_apply (K : Kernel α β) [IsMarkovKernel K] {f : α → β → γ} (hf : Measurable (uncurry f))
    (a : α) : pk K f a = (K a).map (f a) := by
  rw [pk, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left]
  rfl

lemma compProd_pk (ν : Measure α) [IsProbabilityMeasure ν] (ρ : Measure β) [IsProbabilityMeasure ρ]
    {f : α → β → γ} (hf : Measurable (uncurry f)) :
    ν ⊗ₘ pk (Kernel.const α ρ) f = (ν.prod ρ).map fun p => (p.1, f p.1 p.2) := by
  have := Fact.mk hf
  have m : Measurable fun p : α × β => (p.1, f p.1 p.2) := measurable_fst.prodMk hf
  ext S hS
  rw [Measure.compProd_apply hS, Measure.map_apply m hS, Measure.prod_apply (m hS)]
  refine lintegral_congr fun a => ?_
  rw [pk_apply _ hf, Kernel.const_apply, Measure.map_apply (hf.of_uncurry_left)
    (measurable_prodMk_left hS)]
  rfl

/-- Two laws driven by independent randomness agree when they agree for almost every start. -/
lemma map_prod_congr {R R' : Type*} [MeasurableSpace R] [MeasurableSpace R'] (M : Measure α)
    [IsProbabilityMeasure M] (ρ : Measure R) [IsProbabilityMeasure ρ] (ρ' : Measure R')
    [IsProbabilityMeasure ρ'] {f : α → R → γ} {f' : α → R' → γ} (hf : Measurable (uncurry f))
    (hf' : Measurable (uncurry f')) (h : ∀ᵐ a ∂M, ρ.map (f a) = ρ'.map (f' a)) :
    (M.prod ρ).map (uncurry f) = (M.prod ρ').map (uncurry f') := by
  ext S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf' hS, Measure.prod_apply (hf hS),
    Measure.prod_apply (hf' hS)]
  refine lintegral_congr_ae (h.mono fun a ha => ?_)
  have := congrFun (congrArg DFunLike.coe ha) S
  rwa [Measure.map_apply hf.of_uncurry_left hS, Measure.map_apply hf'.of_uncurry_left hS] at this

end Pk

/-! ## Independent uniform variables, read through keys -/

/-- Countably many independent uniform variables. -/
noncomputable abbrev unif : Measure (ℕ → I) := Measure.infinitePi fun _ => (volume : Measure I)

lemma unif_inj {ι : Type*} {k : ι → ℕ} (hk : Injective k) :
    unif.map (fun ω i => ω (k i)) = Measure.infinitePi fun _ : ι => (volume : Measure I) := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have m : Measurable fun (ω : ℕ → I) i => ω (k i) := by fun_prop
  rw [Measure.map_apply m (.pi s.countable_toSet fun i _ => ht i)]
  let t' : ℕ → Set I := fun n => if h : ∃ i, k i = n then t h.choose else Set.univ
  have tk : ∀ i, t' (k i) = t i := fun i => by
    have h : ∃ j, k j = k i := ⟨i, rfl⟩
    simp only [t', dite_eq_left h, hk h.choose_spec]
  have e : (fun (ω : ℕ → I) i => ω (k i)) ⁻¹' Set.pi s t
      = Set.pi (s.map ⟨k, hk⟩ : Finset ℕ) t' := by
    ext ω; simp [Set.mem_pi, tk]
  rw [e, Measure.infinitePi_pi, Finset.prod_map]
  · simp [tk]
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hn
    simpa [tk] using ht i

/-- The law of uniform variables read through keys depends only on which keys coincide. -/
lemma unif_key {ι : Type*} {k k' : ι → ℕ} (h : ∀ i j, k i = k j ↔ k' i = k' j) :
    unif.map (fun ω i => ω (k i)) = unif.map (fun ω i => ω (k' i)) := by
  let q : ι → Set.range k := fun i => ⟨k i, i, rfl⟩
  let r : Set.range k → ℕ := fun c => k' c.2.choose
  have rq : ∀ i, r (q i) = k' i := fun i => (h _ _).1 (q i).2.choose_spec
  have hr : Injective r := by
    intro c d hcd
    have := (h _ _).2 hcd
    rw [c.2.choose_spec, d.2.choose_spec] at this
    exact Subtype.ext this
  have m : Measurable fun (f : Set.range k → I) i => f (q i) := by fun_prop
  have e1 : (fun (ω : ℕ → I) i => ω (k i))
      = (fun (f : Set.range k → I) i => f (q i)) ∘ fun ω c => ω c.1 := rfl
  have e2 : (fun (ω : ℕ → I) i => ω (k' i))
      = (fun (f : Set.range k → I) i => f (q i)) ∘ fun ω c => ω (r c) := by
    funext ω i; simp [rq]
  rw [e1, e2, ← Measure.map_map m (by fun_prop), ← Measure.map_map m (by fun_prop),
    unif_inj Subtype.val_injective, unif_inj hr]

/-- One uniform variable per class against two, class by class. -/
lemma fix_classes {ι Y : Type*} [Finite ι] [MeasurableSpace Y] {k k' : ι → ℕ}
    (hk : ∀ i j, k i = k j ↔ k' i = k' j) {f : ι → I → Y} {g : ι → I × I → Y}
    (mf : ∀ i, Measurable (f i)) (mg : ∀ i, Measurable (g i))
    (hf : ∀ i j, k i = k j → f i = f j) (hg : ∀ i j, k i = k j → g i = g j)
    (h : ∀ i, volume.map (f i) = (volume.prod volume).map (g i)) :
    unif.map (fun ω i => f i (ω (k i)))
      = (unif.prod unif).map fun p i => g i (p.1 (k' i), p.2 (k i)) := by
  have : Fintype (Set.range k) := Fintype.ofFinite _
  let q : ι → Set.range k := fun i => ⟨k i, i, rfl⟩
  let r : Set.range k → ι := fun c => c.2.choose
  have kr : ∀ c, k (r c) = c.1 := fun c => c.2.choose_spec
  have krq : ∀ i, k (r (q i)) = k i := fun i => kr (q i)
  have mq : Measurable fun (a : Set.range k → Y) i => a (q i) := by fun_prop
  have i1 : Injective fun c => k (r c) := fun c d hcd => Subtype.ext (by simpa [kr] using hcd)
  have i2 : Injective fun c => k' (r c) := fun c d hcd => i1 ((hk _ _).2 hcd)
  have mF : Measurable fun (ω : Set.range k → I) c => f (r c) (ω c) :=
    Measurable.of_eval fun c => (mf _).comp (measurable_pi_apply c)
  have mG : Measurable fun (ω : Set.range k → I × I) c => g (r c) (ω c) :=
    Measurable.of_eval fun c => (mg _).comp (measurable_pi_apply c)
  have m1 : Measurable fun (ω : ℕ → I) c => ω (k (r c)) := by fun_prop
  have m2 : Measurable fun (ω : ℕ → I) c => ω (k' (r c)) := by fun_prop
  have e1 : (fun (ω : ℕ → I) i => f i (ω (k i))) = (fun (a : Set.range k → Y) i => a (q i)) ∘
      (fun (ω : Set.range k → I) c => f (r c) (ω c)) ∘ fun ω c => ω (k (r c)) := by
    funext ω i
    simp only [comp_apply, krq, hf _ _ (krq i)]
  let M := MeasurableEquiv.arrowProdEquivProdArrow I I (Set.range k)
  have e2 : (fun (p : (ℕ → I) × (ℕ → I)) i => g i (p.1 (k' i), p.2 (k i)))
      = (fun (a : Set.range k → Y) i => a (q i)) ∘
      (fun (ω : Set.range k → I × I) c => g (r c) (ω c)) ∘ M.symm ∘
        Prod.map (fun ω c => ω (k' (r c))) fun ω c => ω (k (r c)) := by
    funext p i
    simp only [comp_apply, hg _ _ (krq i)]
    show _ = g i (p.1 (k' (r (q i))), p.2 (k (r (q i))))
    rw [krq, (hk _ _).1 (krq i)]
  have pm := (measurePreserving_arrowProdEquivProdArrow I I (Set.range k) (fun _ => volume)
    fun _ => volume).symm.map_eq
  rw [e1, e2, ← Measure.map_map mq (mF.comp m1), ← Measure.map_map mF m1,
    ← Measure.map_map mq (mG.comp (M.symm.measurable.comp (m2.prodMap m1))),
    ← Measure.map_map mG (M.symm.measurable.comp (m2.prodMap m1)),
    ← Measure.map_map M.symm.measurable (m2.prodMap m1),
    ← Measure.map_prod_map _ _ m2 m1, unif_inj i1, unif_inj i2, Measure.infinitePi_eq_pi, pm,
    Measure.pi_map_pi fun c => (mf _).aemeasurable, Measure.pi_map_pi fun c => (mg _).aemeasurable]
  simp only [h]

section Member

/-! ## One tuple member: sampling more players -/

variable {V : Type*}

local notation "Ω" => V → Bool

/-- `x` on the set `B`, false elsewhere. -/
def msk (B x : Ω) : Ω := fun i => B i && x i

@[simp] lemma msk_apply (B x : Ω) (i : V) : msk B x i = (B i && x i) := rfl

lemma msk_msk {B D : Ω} (h : B ≤ D) (x : Ω) : msk B (msk D x) = msk B x := by
  funext i
  have := Bool.le_iff_imp.1 (h i)
  cases hB : B i <;> simp_all

@[fun_prop] lemma measurable_msk : Measurable fun p : Ω × Ω => msk p.1 p.2 :=
  Measurable.of_eval fun i => (Measurable.of_discrete (f := fun b : Bool × Bool => b.1 && b.2)).comp
    (by fun_prop : Measurable fun p : Ω × Ω => (p.1 i, p.2 i))

@[fun_prop]
lemma measurable_msk' (B : Ω) : Measurable (msk B) :=
  measurable_msk.comp measurable_prodMk_left

variable (sees : V → V → Prop)

/-- The hats seen by the players in `B`. -/
noncomputable def view (B : Ω) : Ω := fun i => decide (∃ d, B d = true ∧ sees d i)

lemma view_mono {B D : Ω} (h : B ≤ D) : view sees B ≤ view sees D := by
  intro i
  simp only [view, Bool.le_iff_imp, decide_eq_true_eq]
  rintro ⟨d, hd, hs⟩
  exact ⟨d, Bool.le_iff_imp.1 (h d) hd, hs⟩

lemma measurable_view [Countable V] : Measurable (view sees) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  have : (fun B => view sees B i) ⁻¹' {true} = ⋃ d, ⋃ (_ : sees d i), {B : Ω | B d = true} := by
    ext B; simp [view, and_comm]
  rw [this]
  exact .iUnion fun d => .iUnion fun _ => (measurable_pi_apply (X := fun _ : V => Bool) d)
    (measurableSet_singleton true)

variable {sees}
variable (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ]

/-- No-signalling: the guesses of `B` depend only on what `B` sees. -/
lemma map_msk_eq (hκ : NoSig sees κ) (B : Ω) {x x' : Ω}
    (h : msk (view sees B) x = msk (view sees B) x') :
    (κ x).map (msk B) = (κ x').map (msk B) := by
  have mm := measurable_msk' B
  have := prob_map (κ x) mm
  have := prob_map (κ x') mm
  refine ext_restrict fun F => (map_restrict_eq_iff F _ _).2 fun g => ?_
  rw [Measure.map_apply mm (measurableSet_cyl F g), Measure.map_apply mm (measurableSet_cyl F g)]
  by_cases hg : ∀ j ∈ F, B j = false → g j = false
  · have e : msk B ⁻¹' cyl F g = cyl (F.filter fun j => B j = true) g := by
      ext h
      simp only [cyl, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_filter, msk_apply]
      constructor
      · rintro H j ⟨hj, hB⟩; simpa [hB] using H j hj
      · intro H j hj
        cases hB : B j
        · simp [hg j hj hB]
        · simpa using H j ⟨hj, hB⟩
    rw [e]
    refine (map_restrict_eq_iff _ _ _).1 (hκ _ _ _ fun j hj i hi => ?_) g
    have := congrFun h i
    have hv : view sees B i = true := by
      simpa [view] using ⟨j, (Finset.mem_filter.1 hj).2, hi⟩
    simpa [hv] using this
  · have e : msk B ⁻¹' cyl F g = ∅ := by
      push Not at hg
      obtain ⟨j, hj, hB, hn⟩ := hg
      ext h
      simp only [cyl, Set.mem_preimage, Set.mem_ofPred_eq, msk_apply, Set.mem_empty_iff_false,
        iff_false, not_forall]
      exact ⟨j, hj, by simpa [hB] using hn⟩
    rw [e]; simp

variable [Countable V]

/-- The law of (guesses on `B`, guesses on `E`), with parameter `(colouring, B, E)`. -/
noncomputable def J : Kernel (Ω × Ω × Ω) (Ω × Ω) :=
  pk (κ.comap Prod.fst measurable_fst) fun p g => (msk p.2.1 g, msk p.2.2 g)

omit [Countable V] in
lemma mJ : Measurable (uncurry fun (p : Ω × Ω × Ω) (g : Ω) =>
    (msk p.2.1 g, msk p.2.2 g)) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_msk.comp (by fun_prop : Measurable fun q :
      (Ω × Ω × Ω) × Ω => (q.1.2.1, q.2))
  · exact measurable_msk.comp (by fun_prop : Measurable fun q :
      (Ω × Ω × Ω) × Ω => (q.1.2.2, q.2))

instance : IsMarkovKernel (J κ) := Kernel.IsMarkovKernel.map _ mJ

omit [Countable V] in
lemma J_apply (p) : J κ p = (κ p.1).map fun g => (msk p.2.1 g, msk p.2.2 g) := by
  rw [J, pk_apply _ mJ, Kernel.comap_apply]

/-- A guess on `E` from one on `B` and a uniform variable. -/
noncomputable def H : (Ω × Ω × Ω) × Ω → I → Ω :=
  (Kernel.exists_measurable_map_eq_unitInterval (J κ).condKernel).choose

lemma measurable_H : Measurable (uncurry (H κ)) :=
  (Kernel.exists_measurable_map_eq_unitInterval (J κ).condKernel).choose_spec.1

lemma map_H (p) : volume.map (H κ p) = (J κ).condKernel p :=
  (Kernel.exists_measurable_map_eq_unitInterval (J κ).condKernel).choose_spec.2 p

variable (sees)

/-- One step of the sampling: from guesses `t` of the players in `B` to guesses of those in `E`,
for the colouring `x`, of which only the part seen by `E` is used. -/
noncomputable def st (B E x t : Ω) (u : I) : Ω := fun i =>
  if B i then t i else E i && H κ ((msk (view sees E) x, B, E), t) u i

lemma measurable_st : Measurable fun q : Ω × Ω × Ω × Ω × I =>
    st sees κ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have m1 : Measurable fun q : Ω × Ω × Ω × Ω × I =>
      msk (view sees q.2.1) q.2.2.1 :=
    measurable_msk.comp (((measurable_view sees).comp (by fun_prop)).prodMk (by fun_prop))
  have m2 : Measurable fun q : Ω × Ω × Ω × Ω × I =>
      H κ ((msk (view sees q.2.1) q.2.2.1, q.1, q.2.1), q.2.2.2.1) q.2.2.2.2 :=
    (measurable_H κ).comp (by fun_prop : Measurable fun q : Ω × Ω × Ω ×
      Ω × I => (((msk (view sees q.2.1) q.2.2.1, q.1, q.2.1), q.2.2.2.1), q.2.2.2.2))
  refine Measurable.of_eval fun i => ?_
  exact (Measurable.of_discrete (f := fun b : Bool × Bool × Bool × Bool =>
    if b.1 then b.2.1 else b.2.2.1 && b.2.2.2)).comp
    ((by fun_prop : Measurable fun q : Ω × Ω × Ω × Ω × I =>
      q.1 i).prodMk ((by fun_prop : Measurable fun q : Ω × Ω × Ω ×
      Ω × I => q.2.2.2.1 i).prodMk ((by fun_prop : Measurable fun q : Ω ×
      Ω × Ω × Ω × I => q.2.1 i).prodMk
        ((measurable_pi_apply i).comp m2))))

lemma measurable_st' (B E x : Ω) : Measurable (uncurry (st sees κ B E x)) :=
  (measurable_st sees κ).comp (by fun_prop : Measurable fun q : Ω × I =>
    (B, E, x, q.1, q.2))

/-- The law of the guesses of `B` for the colouring `x`. -/
noncomputable def nu (B x : Ω) : Measure Ω :=
  (κ (msk (view sees B) x)).map (msk B)

instance (B x : Ω) : IsProbabilityMeasure (nu sees κ B x) :=
  prob_map _ (measurable_msk' B)

variable {sees}

/-- A step turns the law on `B` into the law on `E`, jointly. -/
lemma st_law (hκ : NoSig sees κ) {B E : Ω} (h : B ≤ E) (x : Ω) :
    ((nu sees κ B x).prod volume).map (fun p => (p.1, st sees κ B E x p.1 p.2))
      = (nu sees κ E x).map fun g => (msk B g, g) := by
  set p : Ω × Ω × Ω := (msk (view sees E) x, B, E) with hp
  have mH : Measurable (uncurry fun t => H κ (p, t)) :=
    (measurable_H κ).comp (by fun_prop : Measurable fun q : Ω × I => ((p, q.1), q.2))
  have mB := measurable_msk' B
  have mE := measurable_msk' E
  have mg : Measurable fun g : Ω => (msk B g, g) := mB.prodMk measurable_id
  have hf : (J κ).fst p = nu sees κ B x := by
    rw [Kernel.fst_apply, J_apply, Measure.map_map measurable_fst (mB.prodMk mE), nu]
    refine map_msk_eq κ hκ B ?_
    rw [hp, msk_msk (view_mono sees h), msk_msk le_rfl]
  have hd : ((nu sees κ B x).prod volume).map (fun q => (q.1, H κ (p, q.1) q.2)) = J κ p := by
    have := Fact.mk mH
    rw [← compProd_pk _ _ mH]
    conv_rhs => rw [← (J κ).disintegrate (J κ).condKernel, Kernel.compProd_apply_eq_compProd_sectR,
      hf]
    congr 1
    ext1 t
    rw [pk_apply _ mH, Kernel.const_apply, map_H, Kernel.sectR_apply]
  let c : Ω × Ω → Ω × Ω := fun q =>
    (q.1, fun i => if B i then q.1 i else E i && q.2 i)
  have mc : Measurable c := by
    refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
    exact (Measurable.of_discrete (f := fun b : Bool × Bool => if B i then b.1 else E i && b.2)).comp
      (by fun_prop : Measurable fun q : Ω × Ω => (q.1 i, q.2 i))
  have e : (fun q : Ω × I => (q.1, st sees κ B E x q.1 q.2))
      = c ∘ fun q => (q.1, H κ (p, q.1) q.2) := rfl
  have mH' : Measurable fun q : Ω × I => (q.1, H κ (p, q.1) q.2) := measurable_fst.prodMk mH
  rw [e, ← Measure.map_map mc mH', hd, J_apply, nu,
    Measure.map_map mc (mB.prodMk mE), Measure.map_map mg mE]
  congr 1
  funext g
  refine Prod.ext (msk_msk h g).symm (funext fun i => ?_)
  have := Bool.le_iff_imp.1 (h i)
  cases hB : B i <;> simp_all [c]

/-- Two steps through `D` have the law of one step, for almost every start. -/
lemma st_st (hκ : NoSig sees κ) {B D E : Ω} (h : B ≤ D) (h' : D ≤ E) (x : Ω) :
    ∀ᵐ t ∂nu sees κ B x, volume.map (st sees κ B E x t)
      = (volume.prod volume).map fun u : I × I => st sees κ D E x (st sees κ B D x t u.1) u.2 := by
  have m1 := measurable_st' sees κ B E x
  have mBD := measurable_st' sees κ B D x
  have mDE := measurable_st' sees κ D E x
  have m2 : Measurable (uncurry fun (t : Ω) (u : I × I) =>
      st sees κ D E x (st sees κ B D x t u.1) u.2) :=
    mDE.comp ((mBD.comp (by fun_prop : Measurable fun q : Ω × I × I =>
      (q.1, q.2.1))).prodMk (by fun_prop : Measurable fun q : Ω × I × I => q.2.2))
  have := Fact.mk m1
  have := Fact.mk m2
  have key : nu sees κ B x ⊗ₘ pk (Kernel.const _ volume) (st sees κ B E x)
      = nu sees κ B x ⊗ₘ pk (Kernel.const _ (volume.prod volume)) fun t (u : I × I) =>
        st sees κ D E x (st sees κ B D x t u.1) u.2 := by
    rw [compProd_pk _ _ m1, compProd_pk _ _ m2, st_law κ hκ (h.trans h') x]
    let f1 : Ω × I → Ω × Ω := fun p => (p.1, st sees κ B D x p.1 p.2)
    let f2 : (Ω × Ω) × I → Ω × Ω := fun p =>
      (p.1.1, st sees κ D E x p.1.2 p.2)
    let g : Ω → Ω × Ω := fun g => (msk B g, g)
    let g2 : Ω × Ω → Ω × Ω := fun p => (msk B p.1, p.2)
    have mf1 : Measurable f1 := measurable_fst.prodMk mBD
    have mf2 : Measurable f2 := (by fun_prop : Measurable fun p : (Ω × Ω) × I =>
      p.1.1).prodMk (mDE.comp (by fun_prop : Measurable fun p : (Ω × Ω) × I =>
        (p.1.2, p.2)))
    have mg : Measurable g := (measurable_msk' B).prodMk measurable_id
    have mg2 : Measurable g2 := ((measurable_msk' B).comp measurable_fst).prodMk measurable_snd
    have e1 : (fun p : Ω × I × I =>
        (p.1, st sees κ D E x (st sees κ B D x p.1 p.2.1) p.2.2))
        = (f2 ∘ Prod.map f1 id) ∘ MeasurableEquiv.prodAssoc.symm := rfl
    have e2 : f2 ∘ Prod.map g id = g2 ∘ fun p : Ω × I => (p.1, st sees κ D E x p.1 p.2) :=
      rfl
    have e3 : g2 ∘ (fun g => (msk D g, g)) = fun g : Ω => (msk B g, g) := by
      funext w; simp [g2, msk_msk h]
    have as := (measurePreserving_prodAssoc (nu sees κ B x) (volume : Measure I)
      (volume : Measure I)).symm.map_eq
    have fg : ((nu sees κ B x).prod volume).map f1 = (nu sees κ D x).map g := st_law κ hκ h x
    have mDE' : Measurable fun p : Ω × I => (p.1, st sees κ D E x p.1 p.2) :=
      measurable_fst.prodMk mDE
    have mD : Measurable fun g : Ω => (msk D g, g) :=
      (measurable_msk' D).prodMk measurable_id
    rw [e1, ← Measure.map_map (mf2.comp (mf1.prodMap measurable_id)) (MeasurableEquiv.measurable _),
      as, ← Measure.map_map mf2 (mf1.prodMap measurable_id),
      ← Measure.map_prod_map _ _ mf1 measurable_id, fg, Measure.map_prod_map _ _ mg measurable_id,
      Measure.map_map mf2 (mg.prodMap measurable_id), e2,
      ← Measure.map_map mg2 mDE', st_law κ hκ h' x,
      Measure.map_map mg2 mD, e3]
  filter_upwards [Kernel.ae_eq_of_compProd_eq key] with t ht
  rwa [pk_apply _ m1, pk_apply _ m2, Kernel.const_apply, Kernel.const_apply] at ht

end Member

section Members

/-! ## The whole tuple -/

variable {V : Type*} [Countable V] (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool))
  [IsMarkovKernel κ] (e : V → ℕ)

local notation "Ω" => V → Bool

/-- The reports `z a` and `z b` agree on all hats seen by members of `B`. -/
def Agr (B : Ω) (z : V → Ω) (a b : V) : Prop :=
  msk (view sees B) (z a) = msk (view sees B) (z b)

omit [Countable V] in
variable {sees} in
lemma Agr.mono {B D : Ω} (h : B ≤ D) {z : V → Ω} {a b : V} (H : Agr sees D z a b) :
    Agr sees B z a b := by
  rw [Agr, ← msk_msk (view_mono sees h), H, msk_msk (view_mono sees h)]

/-- The first player whose report agrees with that of `a` on the hats seen by `B`. -/
noncomputable def key (B : Ω) (z : V → Ω) (a : V) : ℕ :=
  Nat.find (⟨e a, a, rfl, rfl⟩ : ∃ n, ∃ b, e b = n ∧ Agr sees B z b a)

omit [Countable V] in
variable {e} in
lemma key_iff (he : Injective e) (B : Ω) (z : V → Ω) (a b : V) :
    key sees e B z a = key sees e B z b ↔ Agr sees B z a b := by
  constructor
  · intro h
    obtain ⟨c, hc, h1⟩ := Nat.find_spec (⟨e a, a, rfl, rfl⟩ : ∃ n, ∃ b, e b = n ∧ Agr sees B z b a)
    obtain ⟨d, hd, h2⟩ := Nat.find_spec (⟨e b, b, rfl, rfl⟩ : ∃ n, ∃ c, e c = n ∧ Agr sees B z c b)
    have : c = d := he (hc.trans (h.trans hd.symm))
    subst this
    exact h1.symm.trans h2
  · intro h
    have : ∀ c, Agr sees B z c a ↔ Agr sees B z c b := fun c =>
      ⟨fun H => H.trans h, fun H => H.trans h.symm⟩
    simp only [key, this]

/-- One step of the sampling for the whole tuple; members whose reports agree on the hats seen by
`E` use the same uniform variable. -/
noncomputable def ts (B E : Ω) (z : V → Ω) (s : V → Ω) (ω : ℕ → I) :
    V → Ω := fun a => st sees κ B E (z a) (s a) (ω (key sees e E z a))

lemma measurable_ts (B E : Ω) (z : V → Ω) :
    Measurable (uncurry (ts sees κ e B E z)) :=
  Measurable.of_eval fun a => (measurable_st' sees κ B E (z a)).comp (by fun_prop :
    Measurable fun p : (V → Ω) × (ℕ → I) => (p.1 a, p.2 (key sees e E z a)))

end Members

section Levels

/-! ## Levels -/

variable {V : Type*} (sees : V → V → Prop)

local notation "Ω" => V → Bool

/-- The last level sampled. -/
def top (l : List Ω) : Ω := l.headD fun _ => false

@[simp] lemma top_cons (E : Ω) (l : List Ω) : top (E :: l) = E := rfl

/-- The set `B` contains every player who sees no more than a member does. -/
def Low (B : Ω) : Prop := ∀ d d', (∀ i, sees d i → sees d' i) → B d' = true → B d = true

/-- Increasing lower sets, the largest first. -/
def Ok : List Ω → Prop
  | [] => True
  | E :: l => top l ≤ E ∧ Low sees E ∧ Ok l

/-- The players on whose views the reports `z a` and `z b` agree. -/
noncomputable def Ag (z : V → Ω) (a b : V) : Ω := fun d =>
  decide (∀ i, sees d i → z a i = z b i)

variable {sees} in
lemma agr_iff (B : Ω) (z : V → Ω) (a b : V) : Agr sees B z a b ↔ B ≤ Ag sees z a b := by
  constructor
  · intro h d
    refine Bool.le_iff_imp.2 fun hd => decide_eq_true fun i hi => ?_
    have hv : view sees B i = true := decide_eq_true ⟨d, hd, hi⟩
    simpa [hv] using congrFun h i
  · intro h
    funext i
    simp only [msk_apply]
    cases hv : view sees B i
    · rfl
    · obtain ⟨d, hd, hi⟩ := of_decide_eq_true hv
      rw [of_decide_eq_true (Bool.le_iff_imp.1 (h d) hd) i hi]

/-- Any two views are comparable. -/
def Nested (sees : V → V → Prop) : Prop :=
  ∀ k l, (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i)

variable {sees}

lemma Low.total (hn : Nested sees) {B D : Ω} (hB : Low sees B) (hD : Low sees D) :
    B ≤ D ∨ D ≤ B := by
  by_contra h
  simp only [not_or, Pi.le_def, not_forall, Bool.le_iff_imp] at h
  obtain ⟨⟨b, hb, hb'⟩, d, hd, hd'⟩ := h
  rcases hn b d with h | h
  · exact hb' (hD b d h hd)
  · exact hd' (hB d b h hb)

lemma Ok.low : ∀ {l : List Ω}, Ok sees l → Low sees (top l)
  | [], _ => fun _ _ _ h => h
  | _ :: _, h => h.2.1

end Levels

end R8.H8F.Tuple

#print axioms R8.H8F.Tuple.st_law
#print axioms R8.H8F.Tuple.st_st
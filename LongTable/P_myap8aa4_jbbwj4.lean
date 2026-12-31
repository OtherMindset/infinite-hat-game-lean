import LongTable.P_my9k0wuf_6m5cz4

/-!
# A measurable box with which infinitely many players all win or all lose

Every player sees every hat but their own (`fun j i => j ≠ i`). Player `j` is told a colouring
`y j`; `own y j` is that report with entry `j` set to `false`. Two reports are `Near` when they
differ at finitely many places, and `odd u v` says whether that number is odd. The box gives each
class of near players one fair coin, and the answers of two near players differ exactly when
their reports differ at an odd number of places.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open R3.H3 R5.H5.Box

namespace R8.H8G.Box

variable {V : Type*}

/-! ## Colourings up to finitely many changes -/

/-- The two colourings differ at finitely many places. -/
def Near (u v : V → Bool) : Prop := {k | u k ≠ v k}.Finite

/-- Is the number of places where the two colourings differ odd? (`false` if it is infinite.) -/
noncomputable def odd (u v : V → Bool) : Bool := decide (Odd {k | u k ≠ v k}.ncard)

lemma near_refl (u : V → Bool) : Near u u := by simp [Near]

lemma Near.symm {u v : V → Bool} (h : Near u v) : Near v u := by
  simpa [Near, ne_comm] using h

lemma Near.trans {u v w : V → Bool} (h : Near u v) (h' : Near v w) : Near u w :=
  (h.union h').subset fun k hk => by
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc hk
    exact hk (hc.1.trans hc.2)

/-- The parity of a finite set of differences as a finite sum. -/
lemma odd_eq_sum {u v : V → Bool} (F : Finset V) (hF : ∀ k ∉ F, u k = v k) :
    odd u v = decide (Odd (∑ k ∈ F, if u k ≠ v k then 1 else 0)) := by
  have : {k | u k ≠ v k} = ↑(F.filter fun k => u k ≠ v k) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    exact ⟨fun h => ⟨by_contra fun hk => h (hF k hk), h⟩, fun h => h.2⟩
  rw [odd, this, Set.ncard_coe_finset, Finset.card_filter]

/-- Parities of differences add up. -/
lemma odd_trans {u v w : V → Bool} (h : Near u v) (h' : Near v w) :
    odd u w = xor (odd u v) (odd v w) := by
  let F := h.toFinset ∪ h'.toFinset
  have h1 : ∀ k ∉ F, u k = v k := fun k hk => by
    by_contra hc; exact hk (Finset.mem_union_left _ (h.mem_toFinset.2 hc))
  have h2 : ∀ k ∉ F, v k = w k := fun k hk => by
    by_contra hc; exact hk (Finset.mem_union_right _ (h'.mem_toFinset.2 hc))
  rw [odd_eq_sum F h1, odd_eq_sum F h2, odd_eq_sum F fun k hk => (h1 k hk).trans (h2 k hk)]
  clear_value F
  clear h1 h2
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    simp only [Nat.odd_add, ← Nat.not_odd_iff_even] at ih ⊢
    generalize (∑ k ∈ F, if u k ≠ v k then 1 else 0) = p at *
    generalize (∑ k ∈ F, if v k ≠ w k then 1 else 0) = q at *
    generalize (∑ k ∈ F, if u k ≠ w k then 1 else 0) = r at *
    by_cases hp : Odd p <;> by_cases hq : Odd q <;> by_cases hr : Odd r <;>
      simp [hp, hq, hr] at ih <;>
      cases u a <;> cases v a <;> cases w a <;> simp [hp, hq, hr]

lemma odd_self (u : V → Bool) : odd u u = false := by simp [odd]

lemma near_iff {u v : V → Bool} : Near u v ↔ ∃ F : Finset V, ∀ k ∉ F, u k = v k :=
  ⟨fun h => ⟨h.toFinset, fun _ hk => by_contra fun hc => hk (h.mem_toFinset.2 hc)⟩,
    fun ⟨F, hF⟩ => F.finite_toSet.subset fun k hk => by_contra fun hc => hk (hF k hc)⟩

lemma odd_eq_true_iff {u v : V → Bool} : odd u v = true ↔
    ∃ F : Finset V, (∀ k ∉ F, u k = v k) ∧ Odd (∑ k ∈ F, if u k ≠ v k then 1 else 0) := by
  constructor
  · intro h
    have hn : Near u v := by
      by_contra hc
      rw [odd, Set.Infinite.ncard hc] at h
      simp at h
    obtain ⟨F, hF⟩ := near_iff.1 hn
    exact ⟨F, hF, by simpa using (odd_eq_sum F hF).symm.trans h⟩
  · rintro ⟨F, hF, ho⟩
    rw [odd_eq_sum F hF]; exact decide_eq_true ho

section Measurable

variable [Countable V]

lemma measurableSet_agree (F : Finset V) :
    MeasurableSet {p : (V → Bool) × (V → Bool) | ∀ k ∉ F, p.1 k = p.2 k} := by
  have : {p : (V → Bool) × (V → Bool) | ∀ k ∉ F, p.1 k = p.2 k}
      = ⋂ k, {p | k ∉ F → p.1 k = p.2 k} := by ext; simp
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hk : k ∈ F
  · simp [hk]
  · simpa [hk] using measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_snd)

lemma measurableSet_near : MeasurableSet {p : (V → Bool) × (V → Bool) | Near p.1 p.2} := by
  simp only [near_iff, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun F => measurableSet_agree F

/-- The parity of the differences is a measurable function of the PAIR of colourings. -/
lemma measurable_odd : Measurable fun p : (V → Bool) × (V → Bool) => odd p.1 p.2 := by
  refine measurable_to_bool ?_
  have : (fun p : (V → Bool) × (V → Bool) => odd p.1 p.2) ⁻¹' {true} = ⋃ F : Finset V,
      {p | ∀ k ∉ F, p.1 k = p.2 k} ∩
        {p | Odd (∑ k ∈ F, if p.1 k ≠ p.2 k then 1 else 0)} := by
    ext p; simp [odd_eq_true_iff]
  rw [this]
  refine MeasurableSet.iUnion fun F => (measurableSet_agree F).inter ?_
  have hm : Measurable fun p : (V → Bool) × (V → Bool) =>
      ∑ k ∈ F, if p.1 k ≠ p.2 k then 1 else 0 :=
    Finset.measurable_fun_sum _ fun k _ => Measurable.ite
      (measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)).compl measurable_const measurable_const
  exact hm (Set.to_countable {n : ℕ | Odd n}).measurableSet

end Measurable

/-- All hats with the other colour. -/
def opp (x : V → Bool) : V → Bool := fun i => !x i

/-! ## The box -/

/-- What player `j` is told, with the entry on their own hat replaced by `false`. -/
noncomputable def own (y : V → V → Bool) (j : V) : V → Bool := Function.update (y j) j false

lemma own_congr {y y' : V → V → Bool} {j : V} (h : ∀ i, j ≠ i → y j i = y' j i) :
    own y j = own y' j := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [own]
  · simp [own, hi, h i (Ne.symm hi)]

lemma measurable_own (j : V) : Measurable fun y : V → V → Bool => own y j := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i = j
  · subst hi; simp [own]
  · have : (fun y : V → V → Bool => own y j i) = fun y => y j i := by funext y; simp [own, hi]
    rw [this]
    exact (measurable_pi_apply i).comp (measurable_pi_apply (X := fun _ => V → Bool) j)

variable [Countable V]

/-- A fixed numbering of the players. -/
noncomputable def num (V : Type*) [Countable V] : V → ℕ := (exists_injective_nat V).choose

lemma num_inj : Function.Injective (num V) := (exists_injective_nat V).choose_spec

/-- The first player whose report is near that of `j`. -/
noncomputable def first (y : V → V → Bool) (j : V) : V :=
  Function.argminOn (num V) {i | Near (own y i) (own y j)} ⟨j, near_refl _⟩

lemma first_near (y : V → V → Bool) (j : V) : Near (own y (first y j)) (own y j) :=
  Function.argminOn_mem (num V) {i | Near (own y i) (own y j)} ⟨j, near_refl _⟩

lemma first_le {y : V → V → Bool} {i j : V} (h : Near (own y i) (own y j)) :
    num V (first y j) ≤ num V i :=
  Function.argminOn_le (num V) {i | Near (own y i) (own y j)} h

lemma first_eq_iff {y : V → V → Bool} {i j : V} : first y j = i ↔
    Near (own y i) (own y j) ∧ ∀ i', Near (own y i') (own y j) → num V i ≤ num V i' :=
  ⟨by rintro rfl; exact ⟨first_near y j, fun _ => first_le⟩,
    fun h => num_inj (le_antisymm (first_le h.1) (h.2 _ (first_near y j)))⟩

/-- Players with near reports have the same first player. -/
lemma first_eq_of_near {y : V → V → Bool} {i j : V} (h : Near (own y i) (own y j)) :
    first y i = first y j :=
  first_eq_iff.2 ⟨(first_near y j).trans h.symm, fun _ hi => first_le (hi.trans h)⟩

/-- The answers, given one fair coin for each player: the coin of the first near player, corrected
by the parity of the differences from that player's report. -/
noncomputable def answer (y : V → V → Bool) (c : V → Bool) (j : V) : Bool :=
  xor (c (first y j)) (odd (own y (first y j)) (own y j))

lemma measurable_answer : Measurable fun p : (V → V → Bool) × (V → Bool) => answer p.1 p.2 := by
  refine Measurable.of_eval fun j => measurable_to_bool ?_
  have mp (i : V) : Measurable fun p : (V → V → Bool) × (V → Bool) => (own p.1 i, own p.1 j) :=
    ((measurable_own i).comp measurable_fst).prodMk ((measurable_own j).comp measurable_fst)
  have e : (fun p : (V → V → Bool) × (V → Bool) => answer p.1 p.2 j) ⁻¹' {true} = ⋃ i : V,
      ({p | Near (own p.1 i) (own p.1 j)} ∩
        ⋂ i', {p | Near (own p.1 i') (own p.1 j) → num V i ≤ num V i'}) ∩
      {p | xor (p.2 i) (odd (own p.1 i) (own p.1 j)) = true} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, ← first_eq_iff, answer]
    exact ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨i, rfl, h⟩; exact h⟩
  rw [e]
  refine MeasurableSet.iUnion fun i => ((mp i measurableSet_near).inter
    (MeasurableSet.iInter fun i' => ?_)).inter ?_
  · by_cases hi : num V i ≤ num V i'
    · simp [hi]
    · have := (mp i' measurableSet_near).compl
      simp only [hi, imp_false]
      exact this
  · have : Measurable fun p : (V → V → Bool) × (V → Bool) =>
        xor (p.2 i) (odd (own p.1 i) (own p.1 j)) :=
      (measurable_of_countable fun q : Bool × Bool => xor q.1 q.2).comp
        (((measurable_pi_apply i).comp measurable_snd).prodMk (measurable_odd.comp (mp i)))
    exact this (measurableSet_singleton true)

/-- **The box.** For reports `y`, the law of the answers for independent fair coins. -/
noncomputable def box (V : Type*) [Countable V] : Kernel (V → V → Bool) (V → Bool) :=
  (Kernel.id ×ₖ Kernel.const _ (hats V)).map fun p => answer p.1 p.2

instance : IsMarkovKernel (box V) := by
  unfold box; exact Kernel.IsMarkovKernel.map _ measurable_answer

lemma box_apply (y : V → V → Bool) : box V y = (hats V).map (answer y) := by
  rw [box, Kernel.map_apply _ measurable_answer, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_answer measurable_prodMk_left]
  rfl

/-! ## The same box from a random parity function -/

omit [Countable V]

/-- Colourings up to finitely many changes. -/
def nearSetoid (V : Type*) : Setoid (V → Bool) :=
  ⟨Near, ⟨near_refl, Near.symm, Near.trans⟩⟩

/-- One fair coin for each class of near colourings gives a function `p` of colourings. -/
noncomputable def parityOf (g : Quotient (nearSetoid V) → Bool) (u : V → Bool) : Bool :=
  xor (g (Quotient.mk _ u)) (odd (Quotient.out (Quotient.mk (nearSetoid V) u)) u)

lemma out_near (u : V → Bool) : Near (Quotient.out (Quotient.mk (nearSetoid V) u)) u :=
  Quotient.exact (s := nearSetoid V) (Quotient.out_eq _)

/-- `parityOf g` changes with every single change of the colouring. -/
theorem parityOf_near (g : Quotient (nearSetoid V) → Bool) {u v : V → Bool} (h : Near u v) :
    parityOf g v = xor (parityOf g u) (odd u v) := by
  have e : Quotient.mk (nearSetoid V) u = Quotient.mk (nearSetoid V) v := Quotient.sound h
  rw [parityOf, parityOf, ← e, odd_trans (out_near u) h, Bool.xor_assoc]

/-- Reading fair coins through an injective map gives fair coins. -/
lemma hats_map_comp {A B : Type*} {r : A → B} (hr : Function.Injective r) :
    (hats B).map (fun c a => c (r a)) = hats A := by
  have m : Measurable fun (c : B → Bool) (a : A) => c (r a) :=
    Measurable.of_eval fun a => measurable_pi_apply (r a)
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have : (fun (c : B → Bool) (a : A) => c (r a)) ⁻¹' (Set.pi (↑s) t)
      = Set.pi (↑(s.map ⟨r, hr⟩)) (Function.extend r t fun _ => Set.univ) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coeFn_mk, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      hr.extend_apply]
  rw [this, hats, Measure.infinitePi_pi _ fun b _ => (Set.toFinite _).measurableSet,
    Finset.prod_map]
  simp [hr.extend_apply]

/-- Reversing a fixed set of fair coins gives fair coins. -/
lemma hats_map_xor {A : Type*} (s : A → Bool) :
    (hats A).map (fun c a => xor (c a) (s a)) = hats A := by
  unfold hats
  rw [Measure.infinitePi_map_pi (μ := fun _ => HatGame.fair) (f := fun a b => xor b (s a))
    fun a => measurable_of_countable _]
  congr 1
  funext a
  cases s a
  · simp
  · simpa using HatGame.fair_map_not

variable [Countable V]

/-- **The box is a random parity function.** For every family of reports, the law of the answers is
that of `j ↦ p (own y j)`, where `p` is the parity function drawn with one fair coin per class. -/
theorem box_eq_parityOf (y : V → V → Bool) :
    box V y = (hats (Quotient (nearSetoid V))).map fun g j => parityOf g (own y j) := by
  let R := Set.range (first y)
  have ff (r : R) : first y r.1 = r.1 := by
    obtain ⟨j, hj⟩ := r.2
    rw [← hj]; exact first_eq_of_near (first_near y j)
  let ι : R → Quotient (nearSetoid V) := fun r => Quotient.mk _ (own y r.1)
  have hι : Function.Injective ι := fun r r' h => Subtype.ext <| by
    rw [← ff r, ← ff r']; exact first_eq_of_near (Quotient.exact h)
  let s : R → Bool := fun r => odd (Quotient.out (ι r)) (own y r.1)
  let H : (R → Bool) → V → Bool := fun b j =>
    xor (b ⟨first y j, j, rfl⟩) (odd (own y (first y j)) (own y j))
  have mH : Measurable H := Measurable.of_eval fun j =>
    (measurable_of_countable fun b : Bool => xor b (odd (own y (first y j)) (own y j))).comp
      (measurable_pi_apply (⟨first y j, j, rfl⟩ : R))
  have m1 : Measurable fun (c : V → Bool) (r : R) => c r.1 :=
    Measurable.of_eval fun r => measurable_pi_apply r.1
  have m2 : Measurable fun (g : Quotient (nearSetoid V) → Bool) (r : R) => g (ι r) :=
    Measurable.of_eval fun r => measurable_pi_apply (ι r)
  have m3 : Measurable fun (b : R → Bool) (r : R) => xor (b r) (s r) :=
    Measurable.of_eval fun r => (measurable_of_countable fun b : Bool => xor b (s r)).comp
      (measurable_pi_apply r)
  have e1 : answer y = H ∘ fun (c : V → Bool) (r : R) => c r.1 := rfl
  have e2 : (fun (g : Quotient (nearSetoid V) → Bool) j => parityOf g (own y j))
      = H ∘ (fun (b : R → Bool) (r : R) => xor (b r) (s r)) ∘
        fun (g : Quotient (nearSetoid V) → Bool) (r : R) => g (ι r) := by
    funext g j
    rw [parityOf_near g (first_near y j)]
    rfl
  rw [box_apply, e1, e2, ← Measure.map_map mH m1, ← Measure.map_map mH (m3.comp m2),
    ← Measure.map_map m3 m2, hats_map_comp Subtype.val_injective, hats_map_comp hι, hats_map_xor]

omit [Countable V] in
lemma measurable_parity_answers (y : V → V → Bool) :
    Measurable fun (g : Quotient (nearSetoid V) → Bool) j => parityOf g (own y j) :=
  Measurable.of_eval fun j => (measurable_of_countable fun b : Bool =>
    xor b (odd (Quotient.out (Quotient.mk (nearSetoid V) (own y j))) (own y j))).comp
      (measurable_pi_apply (Quotient.mk (nearSetoid V) (own y j)))

/-- **No-signalling for every set `U` of players, finite or not.** -/
theorem box_noSig_set (U : Set V) (y y' : V → V → Bool)
    (h : ∀ j ∈ U, ∀ i, j ≠ i → y j i = y' j i) :
    (box V y).map U.domRestrict = (box V y').map U.domRestrict := by
  have mr : Measurable (U.domRestrict : (V → Bool) → _) :=
    Measurable.of_eval fun k => measurable_pi_apply k.1
  rw [box_eq_parityOf, box_eq_parityOf, Measure.map_map mr (measurable_parity_answers y),
    Measure.map_map mr (measurable_parity_answers y')]
  congr 1
  funext g j
  exact congrArg (parityOf g) (own_congr (h j.1 j.2))

/-- The box is no-signalling in the sense of this table when everybody sees every other hat. -/
theorem box_noSig : BoxNoSig (fun j i => j ≠ i) (box V) := by
  intro F y y' h
  rw [box_eq_parityOf, box_eq_parityOf,
    Measure.map_map (measurable_restr F) (measurable_parity_answers y),
    Measure.map_map (measurable_restr F) (measurable_parity_answers y')]
  congr 1
  funext g j
  exact congrArg (parityOf g) (own_congr (h j.1 j.2))

/-- **A local model, not claimed jointly measurable.** One probability law on functions `p` from
colourings to colours, every one of them (almost surely) a parity function, gives the box: for all
reports `y`, player `j` answers `p (own y j)`. -/
theorem box_hidden_variable : ∃ μ : Measure ((V → Bool) → Bool), IsProbabilityMeasure μ ∧
    (∀ u v, Near u v → ∀ᵐ p ∂μ, p v = xor (p u) (odd u v)) ∧
    ∀ y, box V y = μ.map fun p j => p (own y j) := by
  have m : Measurable (parityOf (V := V)) := Measurable.of_eval fun u =>
    (measurable_of_countable fun b : Bool =>
      xor b (odd (Quotient.out (Quotient.mk (nearSetoid V) u)) u)).comp
        (measurable_pi_apply (Quotient.mk (nearSetoid V) u))
  refine ⟨(hats _).map parityOf, (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance, ?_, fun y => ?_⟩
  · intro u v h
    have hs : MeasurableSet {p : (V → Bool) → Bool | p v = xor (p u) (odd u v)} :=
      measurableSet_eq_fun (measurable_pi_apply v)
        ((measurable_of_countable fun b : Bool => xor b (odd u v)).comp (measurable_pi_apply u))
    exact (ae_map_iff m.aemeasurable hs).2 (ae_of_all _ fun g => parityOf_near g h)
  · rw [box_eq_parityOf, Measure.map_map (Measurable.of_eval fun j => measurable_pi_apply _) m]
    rfl

/-! ## True reports -/

omit [Countable V] in
lemma odd_own_true (x : V → Bool) (i j : V) :
    odd (own (fun _ => x) i) (own (fun _ => x) j) = xor (x i) (x j) := by
  by_cases hij : i = j
  · subst hij; simp [odd_self]
  rw [odd_eq_sum {i, j} fun k hk => ?_, Finset.sum_pair hij]
  · cases hi : x i <;> cases hj : x j <;> simp [own, hij, Ne.symm hij, hi, hj]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [own, hk.1, hk.2]

omit [Countable V] in
lemma near_own_true (x : V → Bool) (i j : V) : Near (own (fun _ => x) i) (own (fun _ => x) j) :=
  near_iff.2 ⟨{i, j}, fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [own, hk.1, hk.2]⟩

/-- **On true reports** the box says all true colours or all wrong colours, each with
probability `1/2`. -/
theorem box_true [Nonempty V] (x : V → Bool) : onColours (box V) x =
    (2⁻¹ : ℝ≥0∞) • Measure.dirac x + (2⁻¹ : ℝ≥0∞) • Measure.dirac (opp x) := by
  obtain ⟨j0⟩ := ‹Nonempty V›
  let r := first (fun _ => x) j0
  have hr (j : V) : first (fun _ => x) j = r := first_eq_of_near (near_own_true x j j0)
  let G : Bool → V → Bool := fun b j => xor b (xor (x r) (x j))
  have e : answer (fun _ => x) = G ∘ fun c : V → Bool => c r := by
    funext c j
    simp only [answer, hr j, odd_own_true, Function.comp, G]
  have mG : Measurable G := measurable_of_countable G
  have he : (hats V).map (fun c : V → Bool => c r) = HatGame.fair := by
    unfold hats; exact Measure.infinitePi_map_eval (fun _ => HatGame.fair) r
  have sm (b : Bool) : ((2⁻¹ : ℝ≥0∞) • Measure.dirac b).map G = (2⁻¹ : ℝ≥0∞) • (Measure.dirac b).map G :=
    Measure.map_smul _ mG.aemeasurable
  rw [onColours_apply, box_apply, e, ← Measure.map_map mG (measurable_pi_apply r), he,
    HatGame.fair, Measure.map_add _ _ mG, sm, sm, Measure.map_dirac' mG, Measure.map_dirac' mG]
  have g1 : ∀ b, G b = if b = x r then x else opp x := by
    intro b; funext j
    cases b <;> cases h1 : x r <;> cases h2 : x j <;> simp [G, opp, h1, h2]
  cases h : x r
  · rw [g1, g1, h]; simp [add_comm]
  · rw [g1, g1, h]; simp

/-- The law of the pattern of winners: everybody, or nobody, each with probability `1/2`. -/
theorem box_winLaw [Nonempty V] : winLaw (onColours (box V)) =
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ => true) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ => false) := by
  ext T hT
  rw [winLaw, Measure.map_apply measurable_wins hT, play,
    Measure.compProd_apply (measurable_wins hT)]
  have (x : V → Bool) : onColours (box V) x (Prod.mk x ⁻¹' (wins ⁻¹' T)) =
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : V => true)
        + (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : V => false)) T := by
    have mx : MeasurableSet (Prod.mk x ⁻¹' (wins ⁻¹' T)) :=
      measurable_prodMk_left (measurable_wins hT)
    have w1 : wins (x, x) = fun _ => true := by funext j; simp [wins]
    have w2 : wins (x, opp x) = fun _ => false := by funext j; simp [wins, opp]
    rw [box_true]
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ mx,
      Measure.dirac_apply' _ hT, Set.indicator, Set.mem_preimage, w1, w2, Pi.one_apply]
  simp only [this, lintegral_const, measure_univ, mul_one]

/-- **Countably many players who see every hat but their own.** A Markov box on arbitrary reports,
no-signalling, makes everybody win with probability `1/2` and everybody lose with
probability `1/2`. -/
theorem exists_box (V : Type*) [Countable V] [Nonempty V] :
    ∃ β : Kernel (V → V → Bool) (V → Bool), IsMarkovKernel β ∧ BoxNoSig (fun j i => j ≠ i) β ∧
      winLaw (onColours β) {fun _ => true} = 2⁻¹ ∧ winLaw (onColours β) {fun _ => false} = 2⁻¹ := by
  have ne : (fun _ : V => true) ≠ fun _ => false := fun h => by
    simpa using congrFun h (Classical.arbitrary V)
  refine ⟨box V, inferInstance, box_noSig, ?_, ?_⟩ <;>
  · rw [box_winLaw]
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), ne, ne.symm]

/-- The same for kernels on true colourings. -/
theorem exists_kernel (V : Type*) [Countable V] [Nonempty V] :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig (fun j i => j ≠ i) κ ∧
      ∀ x, κ x = (2⁻¹ : ℝ≥0∞) • Measure.dirac x + (2⁻¹ : ℝ≥0∞) • Measure.dirac (opp x) :=
  ⟨onColours (box V), inferInstance, onColours_noSig box_noSig, box_true⟩

theorem exists_box_nonvacuous : ∃ (V : Type) (_ : Countable V), Nonempty V :=
  ⟨ℕ, inferInstance, inferInstance⟩

/-- Infinitely many players. -/
theorem exists_box_instance :
    ∃ β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool), IsMarkovKernel β ∧ BoxNoSig (fun j i => j ≠ i) β ∧
      winLaw (onColours β) {fun _ => true} = 2⁻¹ ∧ winLaw (onColours β) {fun _ => false} = 2⁻¹ :=
  exists_box ℕ

end R8.H8G.Box

#print axioms R8.H8G.Box.measurable_answer
#print axioms R8.H8G.Box.box_eq_parityOf
#print axioms R8.H8G.Box.box_noSig_set
#print axioms R8.H8G.Box.box_noSig
#print axioms R8.H8G.Box.box_hidden_variable
#print axioms R8.H8G.Box.box_true
#print axioms R8.H8G.Box.box_winLaw
#print axioms R8.H8G.Box.exists_box
#print axioms R8.H8G.Box.exists_kernel
#print axioms R8.H8G.Box.exists_box_nonvacuous
#print axioms R8.H8G.Box.exists_box_instance
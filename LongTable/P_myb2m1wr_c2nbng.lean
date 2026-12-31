import LongTable.P_myap8aa4_jbbwj4

/-!
# Finitely many players of the full-sight box are nearly local

Every player sees every hat but their own. `y j` is the colouring reported to player `j`; the
reports are arbitrary and have an arbitrary probability law `ν`. For each finite set `F` of players
and each `ε > 0` there are finitely many shared fair coins and, for each player, a measurable
function of the coins and of that player's own report, such that the joint law of (all reports,
answers of the players in `F`) differs by at most `ε` on every measurable set from that of the box
of post myap8aa4-jbbwj4. The number of coins and the functions depend on `F`, `ν` and `ε`.

The definitions `coins`, `own`, `Near`, `odd`, `num`, `first`, `answer` below restate those of the
imported posts (`hats` of my97tcuq-zapemp, the others of myap8aa4-jbbwj4); `box_eq` says that the
imported `box V y` is the law of `answer y c` for fair coins `c`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Topology

namespace R11.H11A.Approx

open R8.H8G

-- abbreviations used in proofs only
local notation "mpl" => measurable_prodMk_left
local notation "moc" => measurable_of_countable
local notation "moe" => Measurable.of_eval
local notation "mef" => measurableSet_eq_fun
local notation "mres" => Finset.measurable_restrict
local notation "mapp" => Measure.map_apply
local notation "papp" => Measure.prod_apply
local notation "mapmap" => Measure.map_map
local notation "mpi" => measurable_pi_apply

/-! ## The definitions, in full -/

/-- Independent fair coins, one for each element of `I`. -/
noncomputable def coins (I : Type*) : Measure (I → Bool) := Measure.infinitePi fun _ =>
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- The report to player `j`, with the entry on their own hat replaced by `false`. -/
noncomputable def own {V : Type*} (y : V → V → Bool) (j : V) : V → Bool :=
  fun i => if i = j then false else y j i

/-- The two colourings differ at finitely many places. -/
def Near {V : Type*} (u v : V → Bool) : Prop := {k | u k ≠ v k}.Finite

/-- Is the number of places where the two colourings differ odd? (`false` if it is infinite.) -/
noncomputable def odd {V : Type*} (u v : V → Bool) : Bool := decide (Odd {k | u k ≠ v k}.ncard)

/-- A fixed numbering of the players. -/
noncomputable def num (V : Type*) [Countable V] : V → ℕ := (exists_injective_nat V).choose

/-- The first player, in this numbering, whose report is near that of `j`. -/
noncomputable def first {V : Type*} [Countable V] (y : V → V → Bool) (j : V) : V :=
  Function.argminOn (num V) {i | Near (own y i) (own y j)} ⟨j, by simp [Near]⟩

/-- The answers of the box, given one fair coin for each player: the coin of the first near player,
reversed when the two reports differ at an odd number of places. -/
noncomputable def answer {V : Type*} [Countable V] (y : V → V → Bool) (c : V → Bool) (j : V) :
    Bool := xor (c (first y j)) (odd (own y (first y j)) (own y j))

/-! ## They are those of the imported posts -/

lemma coins_eq (I : Type*) : coins I = R3.H3.hats I := rfl

instance (I : Type*) : IsProbabilityMeasure (coins I) := by rw [coins_eq]; infer_instance

variable {V : Type*}

lemma own_eq : own (V := V) = Box.own := by
  funext y j i; by_cases h : i = j <;> simp [own, Box.own, h]

lemma odd_eq : odd (V := V) = Box.odd := rfl

lemma answer_eq [Countable V] : answer (V := V) = Box.answer := by
  have h : first (V := V) = Box.first := by
    funext y j
    simp only [first, Box.first, own_eq]
    rfl
  funext y c j
  simp only [answer, Box.answer, h, own_eq, odd_eq]

/-- The imported box is the law of `answer y c` for fair coins `c`. -/
theorem box_eq [Countable V] (y : V → V → Bool) :
    Box.box V y = (coins V).map fun c => answer y c := by
  rw [Box.box_apply, answer_eq]; rfl

lemma mAns [Countable V] :
    Measurable fun p : (V → V → Bool) × (V → Bool) => answer p.1 p.2 := by
  rw [answer_eq]; exact Box.measurable_answer

lemma mAnsR [Countable V] (y : V → V → Bool) :
    Measurable fun c : V → Bool => answer y c := by
  have h : Measurable fun c : V → Bool => (y, c) := mpl
  have h2 := (mAns (V := V)).comp h
  exact h2

/-! ## The strategy -/

/-- `u` on `A`, `false` elsewhere. -/
noncomputable def cut (A : Finset V) (u : V → Bool) : V → Bool := fun k => if k ∈ A then u k else false

/-- The parity of the number of `true` entries of `u` in `A`. -/
noncomputable def par (A : Finset V) (u : V → Bool) : Bool := Box.odd (cut A u) fun _ => false

lemma odd_eq_par {A : Finset V} {u v : V → Bool} (h : ∀ k ∉ A, u k = v k) :
    Box.odd u v = xor (par A u) (par A v) := by
  have c0 (w : V → Bool) : Box.Near (cut A w) fun _ => false :=
    Box.near_iff.2 ⟨A, fun k hk => by simp [cut, hk]⟩
  have e : Box.odd u v = Box.odd (cut A u) (cut A v) := by
    rw [Box.odd_eq_sum A h, Box.odd_eq_sum A fun k hk => by simp [cut, hk]]
    congr 2
    exact Finset.sum_congr rfl fun k hk => by simp [cut, hk]
  have s (w : V → Bool) : Box.odd (fun _ => false) w = Box.odd w fun _ => false := by
    simp only [Box.odd, ne_comm]
  rw [e, Box.odd_trans (c0 u) (c0 v).symm, s]
  rfl

lemma mPar [Countable V] (A : Finset V) : Measurable (par A) := by
  have : Measurable (cut A) := moe fun k => by
    by_cases hk : k ∈ A
    · simpa [cut, hk] using mpi k
    · simp [cut, hk]
  have h2 : Measurable fun u : V → Bool => (cut A u, fun _ : V => false) :=
    this.prodMk measurable_const
  have h3 := Box.measurable_odd.comp h2
  exact h3

/-- The coin with number `e` (of the window `D`), reversed by the parity on `A`. -/
noncomputable def strat {n : ℕ} (A D : Finset V) (e : (D → Bool) ≃ Fin n) (p : (Fin n → Bool) × (V → Bool)) :
    Bool := xor (p.1 (e (D.restrict p.2))) (par A p.2)

lemma mStrat [Countable V] {n : ℕ} (A D : Finset V) (e : (D → Bool) ≃ Fin n) :
    Measurable (strat A D e) := by
  have h1 : Measurable fun p : (Fin n → Bool) × (V → Bool) =>
      p.1 (e (D.restrict p.2)) := by
    have h2 : Measurable fun q : (Fin n → Bool) × (D → Bool) =>
        q.1 (e q.2) := moc _
    exact h2.comp (measurable_fst.prodMk ((mres D).comp measurable_snd))
  exact (moc fun q : Bool × Bool => xor q.1 q.2).comp
    (h1.prodMk ((mPar A).comp measurable_snd))

/-- On good reports the two laws agree. -/
lemma law_eq [Countable V] {n : ℕ} (F A D : Finset V) (e : (D → Bool) ≃ Fin n) (y : V → V → Bool)
    (h1 : ∀ i ∈ F, ∀ j ∈ F, Near (own y i) (own y j) → ∀ k ∉ A, own y i k = own y j k)
    (h2 : ∀ i ∈ F, ∀ j ∈ F, (∀ k ∈ D, own y i k = own y j k) → Near (own y i) (own y j))
    (hAD : Disjoint A D) :
    (coins V).map (fun c (j : F) => answer y c j) =
      (coins (Fin n)).map fun c (j : F) => strat A D e (c, own y j) := by
  let Q := Quotient (Box.nearSetoid V)
  let cl : F → Q := fun j => Quotient.mk _ (own y j)
  let R := Set.range cl
  let rep : R → F := fun r => r.2.choose
  have hrep (r : R) : cl (rep r) = r.1 := r.2.choose_spec
  let ofF : F → R := fun j => ⟨cl j, j, rfl⟩
  have near_rep (j : F) : Near (own y (rep (ofF j))) (own y j) :=
    Quotient.exact (s := Box.nearSetoid V) (hrep (ofF j))
  let w : F → Fin n := fun j =>
    e (D.restrict (own y j))
  have hw {i j : F} (h : Near (own y i) (own y j)) : w i = w j := by
    have : D.restrict (own y i) = D.restrict (own y j) := funext fun k =>
      h1 i i.2 j j.2 h k fun hk => Finset.disjoint_left.1 hAD hk k.2
    exact congrArg e this
  have inj : Function.Injective fun r : R => w (rep r) := by
    intro r r' h
    have h3 := e.injective h
    have h4 : Near (own y (rep r)) (own y (rep r')) :=
      h2 _ (rep r).2 _ (rep r').2 fun k hk => congrFun h3 ⟨k, hk⟩
    have h5 : cl (rep r) = cl (rep r') := Quotient.sound (s := Box.nearSetoid V) h4
    rw [hrep, hrep] at h5
    exact Subtype.ext h5
  let H : (R → Bool) → F → Bool := fun b j => xor (b (ofF j)) (odd (own y (rep (ofF j))) (own y j))
  have mH : Measurable H := moc H
  let s : R → Bool := fun r => odd (Quotient.out r.1) (own y (rep r))
  let t : R → Bool := fun r => par A (own y (rep r))
  have mx (s : R → Bool) : Measurable fun (b : R → Bool) r => xor (b r) (s r) :=
    moc _
  have mr : Measurable fun (c : Q → Bool) (r : R) => c r.1 :=
    moe fun r => mpi r.1
  have mn : Measurable fun (c : Fin n → Bool) (r : R) => c (w (rep r)) := moc _
  have L : (coins V).map (fun c (j : F) => answer y c j) = (coins R).map H := by
    have a1 : (coins V).map (fun c (j : F) => answer y c j)
        = ((coins V).map fun c => answer y c).map fun a (j : F) => a j := by
      rw [mapmap (moe fun j => mpi _)
        (mAnsR y)]
      rfl
    have a2 : ((fun (a : V → Bool) (j : F) => a j) ∘
        fun (g : Q → Bool) j => Box.parityOf g (Box.own y j)) =
        H ∘ (fun (b : R → Bool) r => xor (b r) (s r)) ∘ fun (g : Q → Bool) (r : R) => g r.1 := by
      funext g j
      have := Box.parityOf_near g (near_rep j)
      simp only [Function.comp, ← own_eq]
      rw [this]
      have e : Quotient.mk (Box.nearSetoid V) (own y (rep (ofF j))) = (ofF j).1 :=
        hrep (ofF j)
      simp only [H, s, Box.parityOf, e]
      rfl
    rw [a1, ← box_eq, Box.box_eq_parityOf,
      mapmap (moe fun j => mpi _)
        (Box.measurable_parity_answers y), a2, ← mapmap mH ((mx s).comp mr),
      ← mapmap (mx s) mr, Box.hats_map_comp Subtype.val_injective,
      Box.hats_map_xor]
    rfl
  rw [L]
  have a3 : (fun (c : Fin n → Bool) (j : F) => strat A D e (c, own y j)) =
      H ∘ (fun (b : R → Bool) r => xor (b r) (t r)) ∘ fun c (r : R) => c (w (rep r)) := by
    funext c j
    have e1 : w (rep (ofF j)) = w j := hw (near_rep j)
    have e2 := odd_eq_par (h1 _ (rep (ofF j)).2 _ j.2 (near_rep j))
    simp only [Function.comp, H, t, odd_eq, e1, e2, strat]
    change xor (c (w j)) _ = _
    cases c (w j) <;> cases par A (own y (rep (ofF j))) <;> cases par A (own y j) <;> rfl
  rw [a3, ← mapmap mH ((mx t).comp mn), ← mapmap (mx t) mn]
  simp only [coins_eq]
  rw [Box.hats_map_comp inj, Box.hats_map_xor]

/-- The first `n` places. -/
noncomputable def upto (V : Type*) [Countable V] (n : ℕ) : Finset V :=
  ((Set.finite_Iio n).preimage (Box.num_inj (V := V)).injOn).toFinset

lemma mem_upto [Countable V] {n : ℕ} {k : V} : k ∈ upto V n ↔ Box.num V k < n := by
  simp [upto]

lemma mEq [Countable V] (S : Set V) :
    MeasurableSet {p : (V → Bool) × (V → Bool) | ∀ k ∈ S, p.1 k = p.2 k} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => mef
    ((mpi k).comp measurable_fst) ((mpi k).comp measurable_snd)

lemma exists_small (ν : Measure (V → V → Bool)) [IsProbabilityMeasure ν] (F : Finset V)
    (E : V × V → ℕ → Set (V → V → Bool)) (mE : ∀ q n, MeasurableSet (E q n))
    (anti : ∀ q, Antitone (E q)) (emp : ∀ q, ⋂ n, E q n = ∅) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ n, ν (⋃ q ∈ F ×ˢ F, E q n) < δ := by
  have h (q : V × V) : Tendsto (fun n => ν (E q n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := ν) (fun n => (mE q n).nullMeasurableSet) (anti q)
      ⟨0, measure_ne_top _ _⟩
    rwa [emp q, measure_empty] at this
  have h2 : Tendsto (fun n => ∑ q ∈ F ×ˢ F, ν (E q n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (F ×ˢ F) fun q _ => h q
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
  exact ⟨n, (measure_biUnion_finset_le _ _).trans_lt hn⟩

/-- Some window works except on an event of probability at most `δ`. -/
lemma exists_window [Countable V] (ν : Measure (V → V → Bool)) [IsProbabilityMeasure ν]
    (F : Finset V) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ (A D : Finset V) (B : Set (V → V → Bool)),
      Disjoint A D ∧ MeasurableSet B ∧ ν B ≤ δ ∧ ∀ y ∉ B,
        (∀ i ∈ F, ∀ j ∈ F, Near (own y i) (own y j) → ∀ k ∉ A, own y i k = own y j k) ∧
        ∀ i ∈ F, ∀ j ∈ F, (∀ k ∈ D, own y i k = own y j k) → Near (own y i) (own y j) := by
  have h2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have mp (q : V × V) : Measurable fun y : V → V → Bool => (own y q.1, own y q.2) := by
    rw [own_eq]; exact (Box.measurable_own _).prodMk (Box.measurable_own _)
  let E1 : V × V → ℕ → Set (V → V → Bool) := fun q n =>
    {y | Near (own y q.1) (own y q.2) ∧ ¬ ∀ k ∈ {k | k ∉ upto V n}, own y q.1 k = own y q.2 k}
  have mE1 (q n) : MeasurableSet (E1 q n) :=
    (mp q Box.measurableSet_near).inter (mp q (mEq _)).compl
  obtain ⟨N, hN⟩ := exists_small ν F E1 mE1
    (fun q n m hnm y hy => ⟨hy.1, fun h => hy.2 fun k hk => h k fun hk' => hk
      (mem_upto.2 ((mem_upto.1 hk').trans_le hnm))⟩)
    (fun q => Set.eq_empty_of_forall_notMem fun y hy => by
      have hy := Set.mem_iInter.1 hy
      obtain ⟨m, hm⟩ := ((hy 0).1.image (Box.num V)).bddAbove
      refine (hy (m + 1)).2 fun k hk => by_contra fun hc => hk (mem_upto.2 ?_)
      exact Nat.lt_succ_of_le (hm ⟨k, hc, rfl⟩)) h2
  let E2 : V × V → ℕ → Set (V → V → Bool) := fun q n =>
    {y | (∀ k ∈ (↑(upto V n \ upto V N) : Set V), own y q.1 k = own y q.2 k) ∧
      ¬ Near (own y q.1) (own y q.2)}
  have mE2 (q n) : MeasurableSet (E2 q n) :=
    (mp q (mEq _)).inter (mp q Box.measurableSet_near).compl
  obtain ⟨M, hM⟩ := exists_small ν F E2 mE2
    (fun q n m hnm y hy => ⟨fun k hk => hy.1 k (by
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_upto] at hk ⊢
      exact ⟨hk.1.trans_le hnm, hk.2⟩), hy.2⟩)
    (fun q => Set.eq_empty_of_forall_notMem fun y hy => by
      have hy := Set.mem_iInter.1 hy
      refine (hy 0).2 ((upto V N).finite_toSet.subset fun k hk => by_contra fun hc => hk ?_)
      refine (hy (Box.num V k + 1)).1 k ?_
      simp only [Finset.coe_sdiff, Set.mem_sdiff, mem_upto, Finset.mem_coe]
      exact ⟨Nat.lt_succ_self _, fun h => hc (mem_upto.2 h)⟩) h2
  refine ⟨upto V N, upto V M \ upto V N,
    (⋃ q ∈ F ×ˢ F, E1 q N) ∪ ⋃ q ∈ F ×ˢ F, E2 q M, Finset.disjoint_sdiff,
    (Finset.measurableSet_biUnion _ fun q _ => mE1 q N).union
      (Finset.measurableSet_biUnion _ fun q _ => mE2 q M), ?_, fun y hy => ⟨?_, ?_⟩⟩
  · exact (measure_union_le _ _).trans ((add_le_add hN.le hM.le).trans (ENNReal.add_halves δ).le)
  · intro i hi j hj hn
    by_contra hc
    exact hy (Or.inl (Set.mem_biUnion (x := (i, j)) (Finset.mk_mem_product hi hj) ⟨hn, hc⟩))
  · intro i hi j hj hn
    by_contra hc
    exact hy (Or.inr (Set.mem_biUnion (x := (i, j)) (Finset.mk_mem_product hi hj) ⟨hn, hc⟩))

/-! ## The theorem -/

lemma prod_le {Y C C' O : Type*} [MeasurableSpace Y] [MeasurableSpace C] [MeasurableSpace C']
    [MeasurableSpace O] (ν : Measure Y) (ρ : Measure C) (ρ' : Measure C') [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ρ'] {f : Y × C → O} {f' : Y × C' → O} (hf : Measurable f)
    (hf' : Measurable f') {B : Set Y} (mB : MeasurableSet B)
    (h : ∀ y ∉ B, ρ.map (fun c => f (y, c)) = ρ'.map fun c => f' (y, c))
    {S : Set (Y × O)} (mS : MeasurableSet S) :
    (ν.prod ρ) {p | (p.1, f p) ∈ S} ≤ (ν.prod ρ') {p | (p.1, f' p) ∈ S} + ν B := by
  have m : MeasurableSet {p : Y × C | (p.1, f p) ∈ S} := (measurable_fst.prodMk hf) mS
  have m' : MeasurableSet {p : Y × C' | (p.1, f' p) ∈ S} := (measurable_fst.prodMk hf') mS
  rw [papp m, papp m', ← lintegral_indicator_one mB,
    ← lintegral_add_right _ (measurable_one.indicator mB)]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ B
  · simp only [hy, Set.indicator_of_mem, Pi.one_apply]
    exact prob_le_one.trans le_add_self
  · simp only [hy, not_false_eq_true, Set.indicator_of_notMem, add_zero]
    have sl : MeasurableSet (Prod.mk y ⁻¹' S) := mpl mS
    have := congrArg (fun μ => μ (Prod.mk y ⁻¹' S)) (h y hy)
    have m1 : Measurable fun c => f (y, c) := hf.comp mpl
    have m2 : Measurable fun c => f' (y, c) := hf'.comp mpl
    rw [mapp m1 sl, mapp m2 sl] at this
    exact this.le

/-- **Finite approximation of the full-sight box.** `V` countable, `F` a finite set of players, `ν`
any probability law of the reports, `ε > 0`. There are `n` shared fair coins and measurable
functions `g j` of (coins, own report of `j`) such that for every measurable set `S` of pairs
(all reports, answers of the players in `F`) the probabilities of `S` under the box and under the
strategy differ by at most `ε`. -/
theorem finite_approximation [Countable V] (F : Finset V) (ν : Measure (V → V → Bool))
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (g : V → (Fin n → Bool) × (V → Bool) → Bool), (∀ j, Measurable (g j)) ∧
      ∀ S : Set ((V → V → Bool) × (F → Bool)), MeasurableSet S →
        |(ν.prod (coins V)).real {p | (p.1, fun j : F => answer p.1 p.2 j) ∈ S} -
          (ν.prod (coins (Fin n))).real {p | (p.1, fun j : F => g j (p.2, own p.1 j)) ∈ S}| ≤ ε := by
  obtain ⟨A, D, B, hAD, mB, hB, good⟩ := exists_window ν F (ENNReal.ofReal_pos.2 hε)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (D → Bool)
  refine ⟨n, fun _ => strat A D e, fun _ => mStrat A D e, fun S mS => ?_⟩
  have hf : Measurable fun p : (V → V → Bool) × (V → Bool) => fun j : F => answer p.1 p.2 j := by
    exact moe fun j => (mpi j.1).comp mAns
  have hf' : Measurable fun p : (V → V → Bool) × (Fin n → Bool) =>
      fun j : F => strat A D e (p.2, own p.1 j) := by
    rw [own_eq]
    exact moe fun j => (mStrat A D e).comp
      (measurable_snd.prodMk ((Box.measurable_own j.1).comp measurable_fst))
  have le (y) (hy : y ∉ B) := law_eq F A D e y (good y hy).1 (good y hy).2 hAD
  have l1 := prod_le ν (coins V) (coins _) hf hf' mB le mS
  have l2 := prod_le ν (coins _) (coins V) hf' hf mB (fun y hy => (le y hy).symm) mS
  have r {a b : ℝ≥0∞} (hb : b ≠ ∞) (h : a ≤ b + ν B) : a.toReal ≤ b.toReal + ε := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩)
      (h.trans (add_le_add_right hB _))
    rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at this
  have r1 := r (measure_ne_top _ _) l1
  have r2 := r (measure_ne_top _ _) l2
  rw [abs_le]
  simp only [measureReal_def]
  constructor <;> linarith

/-- The same with the kernel `box V` of the imported post: its joint law with `ν`, restricted to the
answers of `F`, against the law of (reports, answers of the strategy). -/
theorem finite_approximation_box [Countable V] (F : Finset V) (ν : Measure (V → V → Bool))
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (g : V → (Fin n → Bool) × (V → Bool) → Bool), (∀ j, Measurable (g j)) ∧
      ∀ S : Set ((V → V → Bool) × (F → Bool)), MeasurableSet S →
        |(ν ⊗ₘ (Box.box V).map F.restrict).real S -
          ((ν.prod (coins (Fin n))).map
            fun p => (p.1, fun j : F => g j (p.2, Box.own p.1 j))).real S| ≤ ε := by
  obtain ⟨n, g, hg, h⟩ := finite_approximation F ν hε
  refine ⟨n, g, hg, fun S mS => ?_⟩
  have m1 : Measurable fun p : (V → V → Bool) × (Fin n → Bool) =>
      (p.1, fun j : F => g j (p.2, Box.own p.1 j)) :=
    measurable_fst.prodMk (moe fun j => (hg j).comp
      (measurable_snd.prodMk ((Box.measurable_own j.1).comp measurable_fst)))
  have m2 : Measurable fun p : (V → V → Bool) × (V → Bool) =>
      (p.1, fun j : F => answer p.1 p.2 j) := by
    exact measurable_fst.prodMk (moe fun j =>
      (mpi j.1).comp mAns)
  have e0 : (ν ⊗ₘ (Box.box V).map F.restrict) S =
      (ν.prod (coins V)) {p | (p.1, fun j : F => answer p.1 p.2 j) ∈ S} := by
    change _ = (ν.prod (coins V)) ((fun p => (p.1, fun j : F => answer p.1 p.2 j)) ⁻¹' S)
    rw [Measure.compProd_apply mS, papp (m2 mS)]
    refine lintegral_congr fun y => ?_
    have ma := mAnsR y
    rw [Kernel.map_apply _ (mres F), box_eq,
      mapmap (mres F) ma,
      mapp ((mres F).comp ma) (mpl mS)]
    rfl
  have := h S mS
  rw [own_eq] at this
  rw [map_measureReal_apply m1 mS]
  simp only [measureReal_def, e0] at this ⊢
  exact this

/-! ## Witnesses -/

theorem finite_approximation_nonvacuous : ∃ (V : Type) (_ : Finset V)
    (ν : Measure (V → V → Bool)) (ε : ℝ), Countable V ∧ IsProbabilityMeasure ν ∧ 0 < ε :=
  ⟨ℕ, {0, 1}, Measure.dirac fun _ _ => false, 1, inferInstance, inferInstance, one_pos⟩

/-- Infinitely many players, true reports of fair hats: everybody is told the same colouring. -/
noncomputable def trueReports : Measure (ℕ → ℕ → Bool) := (coins ℕ).map fun x _ => x

lemma mRep : Measurable fun (x : ℕ → Bool) (_ : ℕ) => x :=
  moe fun _ => measurable_id

instance : IsProbabilityMeasure trueReports :=
  (Measure.isProbabilityMeasure_map_iff mRep.aemeasurable).2 inferInstance

/-- **Known value.** With fair hats and true reports, players `0` and `1` of the box are both right
with probability `1/2`; some strategy with finitely many shared coins makes both right with
probability within `1/100` of that. (The hat of `0` is read from the report to `1` and vice versa.)
Two independent fair guesses would give `1/4`. -/
theorem finite_approximation_instance :
    ∃ (n : ℕ) (g : ℕ → (Fin n → Bool) × (ℕ → Bool) → Bool), (∀ j, Measurable (g j)) ∧
      |1 / 2 - (trueReports.prod (coins (Fin n))).real {p | g 0 (p.2, own p.1 0) = p.1 1 0 ∧
        g 1 (p.2, own p.1 1) = p.1 0 1}| ≤ 1 / 100 := by
  obtain ⟨n, g, hg, h⟩ := finite_approximation ({0, 1} : Finset ℕ) trueReports
    (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨n, g, hg, ?_⟩
  let S : Set ((ℕ → ℕ → Bool) × (({0, 1} : Finset ℕ) → Bool)) :=
    {q | q.2 ⟨0, by simp⟩ = q.1 1 0 ∧ q.2 ⟨1, by simp⟩ = q.1 0 1}
  have ev (i j : ℕ) : Measurable fun y : ℕ → ℕ → Bool => y i j :=
    (mpi j).comp (measurable_pi_apply (X := fun _ => ℕ → Bool) i)
  have mS : MeasurableSet S :=
    (mef ((mpi _).comp measurable_snd)
      ((ev 1 0).comp measurable_fst)).inter
    (mef ((mpi _).comp measurable_snd)
      ((ev 0 1).comp measurable_fst))
  have := h S mS
  have key : (trueReports.prod (coins ℕ)).real
      {p | (p.1, fun j : ({0, 1} : Finset ℕ) => answer p.1 p.2 j) ∈ S} = 1 / 2 := by
    have ma := mAns (V := ℕ)
    let U : Set ((ℕ → ℕ → Bool) × (ℕ → Bool)) :=
      {p | answer p.1 p.2 0 = p.1 1 0 ∧ answer p.1 p.2 1 = p.1 0 1}
    have mT : MeasurableSet U :=
      (mef ((mpi 0).comp ma) ((ev 1 0).comp measurable_fst)).inter
      (mef ((mpi 1).comp ma) ((ev 0 1).comp measurable_fst))
    change (trueReports.prod (coins ℕ)).real U = 1 / 2
    have hx (x : ℕ → Bool) : coins ℕ (Prod.mk (fun _ => x) ⁻¹' U) = 2⁻¹ := by
      let T : Set (ℕ → Bool) := {a | a 0 = x 0 ∧ a 1 = x 1}
      have mT' : MeasurableSet T :=
        (mef (mpi 0) measurable_const).inter
          (mef (mpi 1) measurable_const)
      have b := congrArg (fun μ => μ T) (Box.box_true x)
      simp only [R5.H5.Box.onColours_apply, box_eq] at b
      have mc : Measurable fun c => answer (fun _ : ℕ => x) c := mAnsR _
      rw [mapp mc mT'] at b
      refine Eq.trans rfl (b.trans ?_)
      simp [Measure.dirac_apply' _ mT', T, Box.opp]
    rw [measureReal_def, papp mT, trueReports,
      lintegral_map (measurable_measure_prodMk_left mT) mRep]
    simp only [hx, lintegral_const, measure_univ]
    norm_num
  rw [key] at this
  exact this

end R11.H11A.Approx

#print axioms R11.H11A.Approx.box_eq
#print axioms R11.H11A.Approx.finite_approximation
#print axioms R11.H11A.Approx.finite_approximation_box
#print axioms R11.H11A.Approx.finite_approximation_instance
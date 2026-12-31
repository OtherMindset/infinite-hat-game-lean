import LongTable.P_mya3iv6z_05c4k6

/-!
# A graph that is not 3-colourable costs the mean square at least 3

`seesC G` (#mya3iv3m-42kbdh) is a sight relation on the players `V × Fin 3`: `p` sees `q` iff
`p.1 ≠ q.1` and not (`p.2 = q.2` and `p.1`, `q.1` adjacent in `G`). `modelMax sees A` (#my98s5n6-x59lg2)
is the supremum, over measurable no-signalling models, of the mean square of the sum over `A` of the
scores (`1` for a win, `-1` for a loss). By #mya3iv6z-05c4k6 it is `3 |V|^2` iff `G` is 3-colourable.
Here: otherwise it is at most `3 |V|^2 - 3`. So a value known to within an error below `3/2` decides
3-colourability. Deterministic strategies reach `3 |V|^2` under the same condition. The relation is also given as a Boolean function, and the players are counted.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open R3.H3 R6.H6.Colour

namespace R8.H8C.Gap

/-- Integer sum of a triple of results. -/
def s3 (a : Fin 3 → Bool) : ℤ := ∑ k, sg (a k)

/-- `4 Σ_k a_k b_k + 6 - (Σ a)^2 - (Σ b)^2`: for adjacent vertices its mean is zero in every
no-signalling model. -/
def Q (a b : Fin 3 → Bool) : ℤ := 4 * (∑ k, sg (a k) * sg (b k)) + 6 - s3 a ^ 2 - s3 b ^ 2

lemma Q_spec : ∀ a b : Fin 3 → Bool, 0 ≤ 2 * (s3 a - s3 b) ^ 2 + Q a b := by
  decide +kernel

lemma Q_clash : ∀ a b : Fin 3 → Bool, s3 a = s3 b → ∀ k,
    a k ≠ a (k + 1) → a k ≠ a (k + 2) → b k ≠ b (k + 1) → b k ≠ b (k + 2) → Q a b = 16 := by
  decide +kernel

lemma s3_sq : ∀ a : Fin 3 → Bool, s3 a ^ 2 = 9 ∨ s3 a ^ 2 = 1 := by decide +kernel

lemma s3_diff : ∀ a b : Fin 3 → Bool, s3 a ≠ s3 b → 4 ≤ (s3 a - s3 b) ^ 2 := by decide +kernel

variable {V : Type*} (G : SimpleGraph V)

/-- Four times the term of a pair of vertices. -/
noncomputable def T (w : V × Fin 3 → Bool) (u v : V) : ℤ :=
  4 * (s3 (fun k => w (u, k)) - s3 (fun k => w (v, k))) ^ 2 +
    if G.Adj u v then Q (fun k => w (u, k)) (fun k => w (v, k)) else 0

variable {G}

lemma T_ge (w : V × Fin 3 → Bool) (u v : V) :
    2 * (s3 (fun k => w (u, k)) - s3 (fun k => w (v, k))) ^ 2 ≤ T G w u v := by
  unfold T
  split_ifs
  · linarith [Q_spec (fun k => w (u, k)) (fun k => w (v, k))]
  · nlinarith [sq_nonneg (s3 (fun k => w (u, k)) - s3 (fun k => w (v, k)))]

lemma T_nonneg (w : V × Fin 3 → Bool) (u v : V) : 0 ≤ T G w u v :=
  le_trans (by positivity) (T_ge w u v)

variable [Fintype V]

/-- Four different ordered pairs. -/
lemma four (w : V × Fin 3 → Bool) {c : ℤ} {p q r t : V × V} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ t)
    (h4 : q ≠ r) (h5 : q ≠ t) (h6 : r ≠ t) (hp : c ≤ T G w p.1 p.2) (hq : c ≤ T G w q.1 q.2)
    (hr : c ≤ T G w r.1 r.2) (ht : c ≤ T G w t.1 t.2) : 4 * c ≤ ∑ u, ∑ v, T G w u v := by
  rw [← Fintype.sum_prod_type' (fun u v => T G w u v)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {p, q, r, t})
    fun x _ _ => T_nonneg w x.1 x.2)
  rw [Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
  linarith

lemma two (w : V × Fin 3 → Bool) {c : ℤ} {p q : V × V} (h1 : p ≠ q) (hp : c ≤ T G w p.1 p.2)
    (hq : c ≤ T G w q.1 q.2) : 2 * c ≤ ∑ u, ∑ v, T G w u v := by
  rw [← Fintype.sum_prod_type' (fun u v => T G w u v)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {p, q})
    fun x _ _ => T_nonneg w x.1 x.2)
  rw [Finset.sum_pair h1]
  linarith

/-- The pointwise inequality. -/
lemma pointwise (hG : ¬ G.Colorable 3) (w : V × Fin 3 → Bool) (v₀ : V) :
    4 * (9 - s3 (fun k => w (v₀, k)) ^ 2) ≤ ∑ u, ∑ v, T G w u v := by
  have nn : 0 ≤ ∑ u, ∑ v, T G w u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => T_nonneg w u v
  rcases s3_sq (fun k => w (v₀, k)) with h9 | h1
  · rw [h9]; simpa using nn
  rw [h1]
  by_cases hall : ∀ v, s3 (fun k => w (v, k)) = s3 (fun k => w (v₀, k))
  · -- all sums agree: some edge clashes
    have odd (v : V) : ∃ k, w (v, k) ≠ w (v, k + 1) ∧ w (v, k) ≠ w (v, k + 2) := by
      refine exists_odd (fun k => w (v, k)) ?_
      change s3 (fun k => w (v, k)) ^ 2 < 9
      rw [hall v, h1]; norm_num
    choose c hc using odd
    have : ∃ u v, G.Adj u v ∧ c u = c v := by
      by_contra hn
      push Not at hn
      exact hG ⟨SimpleGraph.Coloring.mk c fun {u v} huv => hn u v huv⟩
    obtain ⟨u, v, huv, e⟩ := this
    have t : ∀ u v, G.Adj u v → c u = c v → 16 ≤ T G w u v := by
      intro u v huv e
      have := Q_clash (fun k => w (u, k)) (fun k => w (v, k)) ((hall u).trans (hall v).symm) (c u)
        (hc u).1 (hc u).2 (e ▸ (hc v).1) (e ▸ (hc v).2)
      unfold T
      rw [ite_eq_left huv, this]
      nlinarith [sq_nonneg (s3 (fun k => w (u, k)) - s3 (fun k => w (v, k)))]
    have := two (G := G) w (p := (u, v)) (q := (v, u))
      (fun h => huv.ne (Prod.ext_iff.1 h).1) (t u v huv e) (t v u huv.symm e.symm)
    linarith
  · push Not at hall
    obtain ⟨u, hu⟩ := hall
    have huv : u ≠ v₀ := fun h => hu (by rw [h])
    obtain ⟨x, hx1, hx2⟩ : ∃ x, x ≠ u ∧ x ≠ v₀ := by
      by_contra hn
      push Not at hn
      exact hG ⟨SimpleGraph.Coloring.mk (fun v => if v = u then (0 : Fin 3) else 1) fun {a b} hab => by
        have := hab.ne
        by_cases ha : a = u <;> by_cases hb : b = u
        · exact absurd (ha.trans hb.symm) this
        · simp [ha, hb]
        · simp [ha, hb]
        · exact absurd ((hn a ha).trans (hn b hb).symm) this⟩
    have t : ∀ a b, s3 (fun k => w (a, k)) ≠ s3 (fun k => w (b, k)) → 8 ≤ T G w a b := fun a b h => by
      linarith [T_ge (G := G) w a b, s3_diff _ _ h]
    obtain ⟨y, hxy, hy⟩ : ∃ y, x ≠ y ∧ s3 (fun k => w (x, k)) ≠ s3 (fun k => w (y, k)) := by
      by_cases h : s3 (fun k => w (x, k)) = s3 (fun k => w (u, k))
      · exact ⟨v₀, hx2, h ▸ hu⟩
      · exact ⟨u, hx1, h⟩
    have := four (G := G) w (p := (u, v₀)) (q := (v₀, u)) (r := (x, y)) (t := (y, x))
      (fun h => huv (Prod.ext_iff.1 h).1) (fun h => hx1 (Prod.ext_iff.1 h).1.symm)
      (fun h => hx2 (Prod.ext_iff.1 h).2.symm) (fun h => hx2 (Prod.ext_iff.1 h).1.symm)
      (fun h => hx1 (Prod.ext_iff.1 h).2.symm) (fun h => hxy (Prod.ext_iff.1 h).1)
      (t _ _ hu) (t _ _ hu.symm) (t _ _ hy) (t _ _ hy.symm)
    linarith

section Law

variable {μ : Measure (V × Fin 3 → Bool)} [IsProbabilityMeasure μ]

omit [Fintype V] in
lemma X_cast (v : V) (w : V × Fin 3 → Bool) : X v w = (s3 (fun k => w (v, k)) : ℝ) := by
  simp [X, s3, sgn_eq]

theorem law_le_sub (hG : ¬ G.Colorable 3) (h : SightSym (seesC G) μ) :
    ∫ w, (∑ p, sgn p w) ^ 2 ∂μ ≤ 3 * (Fintype.card V : ℝ) ^ 2 - 3 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact absurd ⟨SimpleGraph.Coloring.mk (fun v => hV.elim v) fun {v} => hV.elim v⟩ hG
  have fin : ∀ f : (V × Fin 3 → Bool) → ℝ, Integrable f μ := fun f => Integrable.of_finite
  -- the mean of one term
  have eT (u v : V) : ∫ w, (T G w u v : ℝ) ∂μ = 4 * ∫ w, (X u w - X v w) ^ 2 ∂μ := by
    by_cases huv : G.Adj u v
    swap
    · rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [T, ite_eq_right huv, X_cast]; push_cast; ring
    have e (w : V × Fin 3 → Bool) : (T G w u v : ℝ) = 4 * (X u w - X v w) ^ 2 +
        (4 * (∑ k, sgn (u, k) w * sgn (v, k) w) + 6 - X u w * X u w - X v w * X v w) := by
      simp only [T, ite_eq_left huv, Q, X_cast, sgn_eq]; push_cast; ring
    have z : ∫ w, ∑ k, sgn (u, k) w * sgn (v, k) w ∂μ = 0 := by
      rw [integral_finsetSum _ fun _ _ => int_mul _ _]
      exact Finset.sum_eq_zero fun k _ =>
        pair_zero h (fun e => huv.ne (Prod.ext_iff.1 e).1) fun e => e.2 ⟨rfl, huv⟩
    simp_rw [e]
    rw [integral_add (fin _) (fin _), integral_sub (fin _) (fin _), integral_sub (fin _) (fin _),
      integral_add (fin _) (fin _), integral_const_mul, integral_const_mul, z, X_sq h, X_sq h]
    simp; norm_num
  have p1 : ∫ w, (4 * (9 - X v₀ w * X v₀ w) : ℝ) ∂μ ≤ ∫ w, ∑ u, ∑ v, (T G w u v : ℝ) ∂μ := by
    refine integral_mono (fin _) (fin _) fun w => ?_
    have := pointwise hG w v₀
    have h2 : ((4 * (9 - s3 (fun k => w (v₀, k)) ^ 2) : ℤ) : ℝ) ≤ ((∑ u, ∑ v, T G w u v : ℤ) : ℝ) :=
      Int.cast_le.2 this
    push_cast at h2
    simp only [X_cast]
    linarith
  rw [integral_const_mul, integral_sub (fin _) (fin _), X_sq h,
    integral_finsetSum _ fun _ _ => fin _] at p1
  have p2 : ∑ u : V, ∫ w, ∑ v, (T G w u v : ℝ) ∂μ
      = 4 * ∑ u : V, ∑ v : V, ∫ w, (X u w - X v w) ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun _ _ => fin _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => eT u v
  rw [p2] at p1
  have := total h
  simp at p1
  linarith

end Law

/-- **Gap.** If `G` is not 3-colourable, the largest mean square is at most `3 |V|^2 - 3`. -/
theorem modelMax_le_sub_three (hG : ¬ G.Colorable 3) :
    modelMax (seesC G) Finset.univ ≤ 3 * (Fintype.card V : ℝ) ^ 2 - 3 := by
  obtain ⟨κ, _, hκ, e⟩ := R6.H6.Max.exists_max (seesC G) Finset.univ
  rw [← e, meanSquare_eq]
  exact law_le_sub hG (winLaw_sightSym κ hκ.flip)

/-- **An approximate value decides.** A number within less than `3/2` of the largest mean square
exceeds `3 |V|^2 - 3/2` iff `G` is 3-colourable. -/
theorem approx_decides (r : ℝ) (hr : |r - modelMax (seesC G) Finset.univ| < 3 / 2) :
    3 * (Fintype.card V : ℝ) ^ 2 - 3 / 2 < r ↔ G.Colorable 3 := by
  rw [abs_lt] at hr
  constructor
  · intro h
    by_contra hG
    linarith [modelMax_le_sub_three hG]
  · intro hG
    have := (R6.H6.Max.modelMax_eq_iff G).2 hG
    linarith [hr.1]

/-! ## Deterministic strategies: a colouring gives a parity strategy with the largest mean square -/

section Strategy

/-- The product of the scores `±1` of the hats in class `i` of `b`. -/
noncomputable def par (b : V × Fin 3 → Fin 3) (i : Fin 3) (x : V × Fin 3 → Bool) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p => b p = i), sgn p x

/-- Player `p` guesses so that the product over its class would be `1`. -/
noncomputable def parity (b : V × Fin 3 → Fin 3) (x : V × Fin 3 → Bool) (p : V × Fin 3) : Bool :=
  decide (∏ q ∈ (Finset.univ.filter (fun q => b q = b p)).erase p, sgn q x = 1)

omit [Fintype V] in
lemma sgn_cases (p : V × Fin 3) (x : V × Fin 3 → Bool) :
    (x p = true ∧ sgn p x = 1) ∨ (x p = false ∧ sgn p x = -1) := by
  cases h : x p <;> simp [sgn, h]

omit [Fintype V] in
lemma prod_cases (S : Finset (V × Fin 3)) (x : V × Fin 3 → Bool) :
    ∏ q ∈ S, sgn q x = 1 ∨ ∏ q ∈ S, sgn q x = -1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    rcases sgn_cases a x with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases ih with h' | h' <;> rw [h, h'] <;> simp

lemma score_parity (b : V × Fin 3 → Fin 3) (x : V × Fin 3 → Bool) (p : V × Fin 3) :
    sgn p (wins (x, parity b x)) = par b (b p) x := by
  have hp : p ∈ Finset.univ.filter (fun q => b q = b p) := by simp
  rw [par, ← Finset.mul_prod_erase _ _ hp]
  have hw : sgn p (wins (x, parity b x)) = if parity b x p = x p then 1 else -1 := by
    simp [sgn, wins]
  rw [hw, parity]
  rcases sgn_cases p x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases prod_cases ((Finset.univ.filter (fun q => b q = b p)).erase p) x with h3 | h3 <;>
    rw [h1, h2, h3] <;> norm_num

lemma par_mul_self (b : V × Fin 3 → Fin 3) (i : Fin 3) (x : V × Fin 3 → Bool) :
    par b i x * par b i x = 1 := by
  rcases prod_cases (Finset.univ.filter (fun p => b p = i)) x with h | h <;>
    simp only [par, h] <;> norm_num

lemma par_flip (b : V × Fin 3 → Fin 3) (p : V × Fin 3) (i : Fin 3) (x : V × Fin 3 → Bool) :
    par b i (flip1 p x) = if b p = i then - par b i x else par b i x := by
  have other : ∀ q, q ≠ p → sgn q (flip1 p x) = sgn q x := fun q h => by simp [sgn, flip1, h]
  have self : sgn p (flip1 p x) = - sgn p x := by cases h : x p <;> simp [sgn, flip1, h]
  split_ifs with h
  · have hp : p ∈ Finset.univ.filter (fun q => b q = i) := by simp [h]
    rw [par, par, ← Finset.mul_prod_erase _ _ hp, ← Finset.mul_prod_erase _ _ hp, self,
      Finset.prod_congr rfl fun q hq => other q (Finset.ne_of_mem_erase hq)]
    ring
  · exact Finset.prod_congr rfl fun q hq => other q fun e => h (by
      rw [← e]; exact (Finset.mem_filter.1 hq).2)

lemma par_orth (b : V × Fin 3 → Fin 3) {i j : Fin 3} (hij : i ≠ j) (hi : ∃ p, b p = i) :
    ∫ x, par b i x * par b j x ∂hats (V × Fin 3) = 0 := by
  obtain ⟨p, hp⟩ := hi
  have fin : ∀ f : (V × Fin 3 → Bool) → ℝ, Integrable f (hats (V × Fin 3)) :=
    fun f => Integrable.of_finite
  have e : ∫ x, par b i x * par b j x ∂hats (V × Fin 3)
      = ∫ x, par b i (flip1 p x) * par b j (flip1 p x) ∂hats (V × Fin 3) := by
    conv_lhs => rw [← hats_map_flip1 p]
    rw [integral_map (measurable_flip1 p).aemeasurable Integrable.of_finite.aestronglyMeasurable]
  have : ∀ x, par b i (flip1 p x) * par b j (flip1 p x) = -(par b i x * par b j x) := fun x => by
    rw [par_flip, par_flip, ite_eq_left hp, ite_eq_right (fun h => hij (hp.symm.trans h))]; ring
  simp_rw [this, integral_neg] at e
  linarith

/-- **The same for deterministic strategies.** -/
theorem strategy_attains_iff_colourable (G : SimpleGraph V) :
    (∃ f, IsStrategy (seesC G) f ∧
      ∫ x, (∑ p, sgn p (wins (x, f x))) ^ 2 ∂hats (V × Fin 3) = 3 * (Fintype.card V : ℝ) ^ 2) ↔
      G.Colorable 3 := by
  have fin : ∀ f : (V × Fin 3 → Bool) → ℝ, Integrable f (hats (V × Fin 3)) :=
    fun f => Integrable.of_finite
  constructor
  · rintro ⟨f, hf, h⟩
    refine (attains_iff_colourable G).1 ⟨Kernel.deterministic f hf.meas, inferInstance, ?_, ?_⟩
    · intro F x y hxy
      rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
        Measure.map_dirac' (measurable_restr F), Measure.map_dirac' (measurable_restr F)]
      congr 1
      funext k
      exact hf.sight k.1 _ _ fun i hi => hxy k.1 k.2 i hi
    · have m : Measurable fun x : V × Fin 3 → Bool => (x, f x) := measurable_id.prodMk hf.meas
      rw [← h, meanSquare, play, Measure.compProd_deterministic,
        integral_map m.aemeasurable Integrable.of_finite.aestronglyMeasurable]
  · rintro ⟨c⟩
    let b : V × Fin 3 → Fin 3 := fun p => c p.1 + p.2
    have hB : ∀ p q, p ≠ q → b p = b q → seesC G p q := by
      rintro ⟨u, i⟩ ⟨v, j⟩ hne e
      refine ⟨fun huv => ?_, fun ⟨hij, ha⟩ => ?_⟩
      · obtain rfl : u = v := huv
        exact hne (by rw [add_left_cancel (show c u + i = c u + j from e)])
      · obtain rfl : i = j := hij
        exact c.valid ha (add_right_cancel (show c u + i = c v + i from e))
    refine ⟨parity b, ⟨Measurable.of_discrete, fun p x y hxy => ?_⟩, ?_⟩
    · simp only [parity]
      rw [Finset.prod_congr rfl fun q hq => ?_]
      have hq' := Finset.mem_erase.1 hq
      simp only [sgn, hxy q (hB p q hq'.1.symm (Finset.mem_filter.1 hq'.2).2.symm)]
    have e (x : V × Fin 3 → Bool) : (∑ p, sgn p (wins (x, parity b x))) ^ 2 =
        (Fintype.card V : ℝ) ^ 2 * ∑ i, ∑ j, par b i x * par b j x := by
      have : ∑ p, sgn p (wins (x, parity b x)) = (Fintype.card V : ℝ) * ∑ i, par b i x := by
        simp_rw [score_parity]
        rw [Fintype.sum_prod_type]
        have (v : V) : ∑ k : Fin 3, par b (b (v, k)) x = ∑ i, par b i x :=
          Fintype.sum_equiv (Equiv.addLeft (c v)) _ _ fun k => rfl
        simp [this]
      rw [this, mul_pow, ← Finset.sum_mul_sum, sq (∑ i, par b i x)]
    simp_rw [e]
    rw [integral_const_mul]
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · simp
    have hi : ∀ i : Fin 3, ∃ p, b p = i := fun i => ⟨(v₀, i - c v₀), by simp [b]⟩
    rw [integral_finsetSum _ fun _ _ => fin _]
    have (i : Fin 3) : ∫ x, ∑ j, par b i x * par b j x ∂hats (V × Fin 3) = 1 := by
      rw [integral_finsetSum _ fun _ _ => fin _, Finset.sum_eq_single i]
      · simp [par_mul_self]
      · exact fun j _ hj => par_orth b hj.symm (hi i)
      · simp
    simp [this]; ring

end Strategy

/-- The relation as a Boolean function of a Boolean adjacency matrix on `m` vertices. -/
def seesB (m : ℕ) (adj : Fin m → Fin m → Bool) (p q : Fin m × Fin 3) : Bool :=
  (p.1 != q.1) && !((p.2 == q.2) && adj p.1 q.1)

/-- The Boolean function is the relation, and there are `3 m` players. -/
theorem instance_spec (m : ℕ) (H : SimpleGraph (Fin m)) (adj : Fin m → Fin m → Bool)
    (h : ∀ i j, adj i j = true ↔ H.Adj i j) :
    (∀ p q, seesB m adj p q = true ↔ seesC H p q) ∧ Fintype.card (Fin m × Fin 3) = 3 * m := by
  refine ⟨fun p q => ?_, by simp [mul_comm]⟩
  simp [seesB, seesC, ← h, imp_iff_not_or]

/-- The hypothesis of the gap theorem can hold. -/
theorem modelMax_le_sub_three_nonvacuous :
    ∃ G : SimpleGraph (Fin 4), ¬ G.Colorable 3 := by
  refine ⟨⊤, ?_⟩
  rintro ⟨c⟩
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => c v) (by simp)
  exact c.valid (show (⊤ : SimpleGraph (Fin 4)).Adj i j from hij) e

/-- Known case: the complete graph on four vertices, twelve players. -/
theorem modelMax_le_sub_three_instance :
    modelMax (seesC (⊤ : SimpleGraph (Fin 4))) Finset.univ ≤ 45 := by
  have := modelMax_le_sub_three (G := (⊤ : SimpleGraph (Fin 4))) (by
    rintro ⟨c⟩
    obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => c v) (by simp)
    exact c.valid (show (⊤ : SimpleGraph (Fin 4)).Adj i j from hij) e)
  refine this.trans (le_of_eq ?_)
  norm_num

end R8.H8C.Gap

#print axioms R8.H8C.Gap.modelMax_le_sub_three
#print axioms R8.H8C.Gap.approx_decides
#print axioms R8.H8C.Gap.strategy_attains_iff_colourable
#print axioms R8.H8C.Gap.instance_spec
#print axioms R8.H8C.Gap.modelMax_le_sub_three_nonvacuous
#print axioms R8.H8C.Gap.modelMax_le_sub_three_instance
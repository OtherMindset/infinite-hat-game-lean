import LongTable.P_mya3uyx2_dbb8jm

/-!
# Every no-signalling model extends to a full box exactly when the views are disjoint or cored

Third of three files. The last section restates every definition the two headline theorems use,
so that they can be read from this file alone. The two obstructions and the disjoint case are in
the first file, the nested case in the second.
-/

set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace R6.H6L.Extend

universe u
variable {V : Type u} [Fintype V] (sees : V → V → Prop)

/-! ## The core case -/

theorem extendable_of_cored (h : Cored sees) : Extendable sees := by
  obtain ⟨C, hC1, hC2, hC3⟩ := h
  intro κ hκ
  set D : Finset V := univ.filter fun k => ∀ i, sees k i → C i with hD
  have memD : ∀ k, k ∈ D ↔ ∀ i, sees k i → C i := fun k => by simp [hD]
  obtain ⟨Ω, _, μ, s, h0, h1, hloc, hlaw⟩ := local_chain sees hκ D
    (fun k hk l hl => hC2 k l ((memD k).1 hk) ((memD l).1 hl))
  have sees_core : ∀ k, k ∉ D → ∀ i, C i → sees k i := fun k hk =>
    (hC1 k).resolve_left (fun h => hk ((memD k).2 h))
  -- the part of a report on the core
  let r : (V → Bool) → V → Bool := fun v i => if C i then v i else false
  have r_C : ∀ v i, C i → r v i = v i := fun v i hi => by simp [r, hi]
  -- one colouring for each value `c` of the core
  let z : (V → V → Bool) → (V → Bool) → V → Bool := fun y c i =>
    if C i then c i else
      if e : ∃ j, j ∉ D ∧ r (y j) = c ∧ sees j i then y e.choose i else false
  have z_C : ∀ y c i, C i → z y c i = c i := fun y c i hi => by simp [z, hi]
  have z_out : ∀ y c j i, j ∉ D → r (y j) = c → sees j i → ¬ C i → z y c i = y j i := by
    intro y c j i hj hr hs hi
    have e : ∃ j, j ∉ D ∧ r (y j) = c ∧ sees j i := ⟨j, hj, hr, hs⟩
    have : e.choose = j := by
      by_contra ne
      exact hi (hC3 _ _ ne (fun h => e.choose_spec.1 ((memD _).2 h))
        (fun h => hj ((memD _).2 h)) i e.choose_spec.2.2 hs)
    simp only [z, if_neg hi, dif_pos e, this]
  let gc : Ω → (V → Bool) → V → Bool := fun ω c k => s ω k c
  let N : Ω → (V → Bool) → (V → V → Bool) → ℝ := fun ω c y => marg D (κ (z y c)) (gc ω c)
  let ν : Ω → (V → Bool) → (V → V → Bool) → (V → Bool) → ℝ := fun ω c y g =>
    if N ω c y = 0 then 1 / (Fintype.card (V → Bool)) else
      (if ∀ k ∈ D, g k = gc ω c k then κ (z y c) g else 0) / N ω c y
  have ν0 : ∀ ω c y g, 0 ≤ ν ω c y g := fun ω c y g => by
    simp only [ν]; split_ifs
    · positivity
    · exact div_nonneg ((hκ.1 _).1 _) (marg_nonneg (hκ.1 _).1 _)
    · simp
  have ν1 : ∀ ω c y, ∑ g, ν ω c y g = 1 := fun ω c y => by
    simp only [ν]; split_ifs with hN
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self]
      exact_mod_cast Fintype.card_ne_zero
    · rw [← sum_div, ← marg_eq_ite]; exact div_self hN
  let out : Ω → ((V → Bool) → V → Bool) → (V → V → Bool) → V → Bool := fun ω H y k =>
    if k ∈ D then s ω k (y k) else H (r (y k)) k
  let P : (V → V → Bool) → (V → Bool) → ℝ := fun y g =>
    ∑ ω, μ ω * ∑ H : (V → Bool) → V → Bool, if out ω H y = g then ∏ c, ν ω c y (H c) else 0
  -- marginals factorise over the values of the core
  have mP : ∀ (F : Finset V) y g, marg F (P y) g
      = ∑ ω, μ ω * if ∀ k ∈ F, k ∈ D → s ω k (y k) = g k then
          ∏ c, marg (F.filter fun k => k ∉ D ∧ r (y k) = c) (ν ω c y) g else 0 := by
    intro F y g
    unfold marg
    simp only [P]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum, sum_comm]
    congr 1
    have e1 : ∀ H : (V → Bool) → V → Bool,
        (∑ h ∈ univ.filter (fun h : V → Bool => ∀ j ∈ F, h j = g j),
            if out ω H y = h then ∏ c, ν ω c y (H c) else 0)
          = if ∀ j ∈ F, out ω H y j = g j then ∏ c, ν ω c y (H c) else 0 := by
      intro H
      rw [sum_ite_eq]; simp
    simp only [e1]
    have e2 : ∀ H : (V → Bool) → V → Bool, (∀ j ∈ F, out ω H y j = g j) ↔
        (∀ k ∈ F, k ∈ D → s ω k (y k) = g k) ∧
          ∀ c, ∀ k ∈ F.filter (fun k => k ∉ D ∧ r (y k) = c), H c k = g k := by
      intro H
      constructor
      · intro h
        refine ⟨fun k hk hkD => ?_, fun c k hk => ?_⟩
        · simpa [out, hkD] using h k hk
        · obtain ⟨hkF, hkD, rfl⟩ := mem_filter.1 hk
          simpa [out, hkD] using h k hkF
      · rintro ⟨h1, h2⟩ k hk
        by_cases hkD : k ∈ D
        · simpa [out, hkD] using h1 k hk hkD
        · simpa [out, hkD] using h2 _ k (mem_filter.2 ⟨hk, hkD, rfl⟩)
    simp only [e2, ite_and]
    split_ifs
    · simp only [sum_filter]
      rw [Fintype.prod_sum (fun c (h : V → Bool) =>
        if ∀ j ∈ F.filter (fun k => k ∉ D ∧ r (y k) = c), h j = g j then ν ω c y h else 0)]
      refine sum_congr rfl fun H _ => ?_
      rw [Fintype.prod_ite_zero]
    · simp
  -- on the players outside `D` the law of one value is a marginal of `κ`
  have mν : ∀ ω c y (G : Finset V) (g g' : V → Bool), Disjoint D G → N ω c y ≠ 0 →
      (∀ k ∈ D, g' k = gc ω c k) → (∀ k ∈ G, g' k = g k) →
      marg G (ν ω c y) g = marg (D ∪ G) (κ (z y c)) g' / N ω c y := by
    intro ω c y G g g' hdis hN hD' hG
    unfold marg
    rw [sum_div, sum_filter, sum_filter]
    refine sum_congr rfl fun h _ => ?_
    have e : (∀ j ∈ D ∪ G, h j = g' j) ↔ (∀ k ∈ D, h k = gc ω c k) ∧ ∀ j ∈ G, h j = g j := by
      rw [forall_mem_union]
      exact and_congr (forall₂_congr fun k hk => by rw [hD' k hk])
        (forall₂_congr fun k hk => by rw [hG k hk])
    simp only [ν, if_neg hN, e, and_comm (a := ∀ k ∈ D, h k = gc ω c k), ite_and]
    split_ifs <;> simp
  have disD : ∀ (F : Finset V) (y : V → V → Bool) c,
      Disjoint D (F.filter fun k => k ∉ D ∧ r (y k) = c) := fun F y c =>
    disjoint_left.2 fun k hk h => (mem_filter.1 h).2.1 hk
  refine ⟨P, ⟨fun y => ⟨fun g => ?_, ?_⟩, fun F y y' hy g => ?_⟩, fun x g => ?_⟩
  · exact sum_nonneg fun ω _ => mul_nonneg (h0 _) (sum_nonneg fun H _ => by
      split_ifs
      · exact prod_nonneg fun c _ => ν0 _ _ _ _
      · exact le_rfl)
  · have := mP ∅ y (fun _ => false)
    rw [marg_empty] at this
    rw [this]
    have e : ∀ ω c, marg (∅ : Finset V) (ν ω c y) (fun _ => false) = 1 := fun ω c => by
      rw [marg_empty, ν1]
    simp [filter_empty, e, h1]
  · rw [mP, mP]
    refine sum_congr rfl fun ω _ => ?_
    have hr : ∀ k ∈ F, k ∉ D → r (y k) = r (y' k) := fun k hk hkD => funext fun i => by
      by_cases hi : C i
      · rw [r_C _ _ hi, r_C _ _ hi, hy k hk i (sees_core k hkD i hi)]
      · simp [r, hi]
    have hs : ∀ k ∈ F, s ω k (y k) = s ω k (y' k) := fun k hk => hloc _ _ _ _ (hy k hk)
    have hF : ∀ c, (F.filter fun k => k ∉ D ∧ r (y k) = c)
        = F.filter fun k => k ∉ D ∧ r (y' k) = c := fun c =>
      filter_congr fun k hk => and_congr_right fun hkD => by rw [hr k hk hkD]
    have hm : ∀ c, marg (F.filter fun k => k ∉ D ∧ r (y k) = c) (ν ω c y) g
        = marg (F.filter fun k => k ∉ D ∧ r (y' k) = c) (ν ω c y') g := by
      intro c
      rw [← hF c]
      set G := F.filter fun k => k ∉ D ∧ r (y k) = c with hG
      have hN : N ω c y = N ω c y' := hκ.2 D _ _ (fun k hk i hi => by
        rw [z_C _ _ _ ((memD k).1 hk i hi), z_C _ _ _ ((memD k).1 hk i hi)]) _
      by_cases hN0 : N ω c y = 0
      · have : ν ω c y = ν ω c y' := by
          funext h; simp only [ν, ← hN, if_pos hN0]
        rw [this]
      let g' : V → Bool := fun k => if k ∈ D then gc ω c k else g k
      have e1 : ∀ k ∈ D, g' k = gc ω c k := fun k hk => by simp [g', hk]
      have e2 : ∀ k ∈ G, g' k = g k := fun k hk => by
        simp [g', (mem_filter.1 hk).2.1]
      rw [mν ω c y G g g' (disD _ _ _) hN0 e1 e2,
        mν ω c y' G g g' (disD _ _ _) (hN ▸ hN0) e1 e2, ← hN]
      congr 1
      refine hκ.2 _ _ _ (fun k hk i hi => ?_) _
      by_cases hiC : C i
      · rw [z_C _ _ _ hiC, z_C _ _ _ hiC]
      rcases mem_union.1 hk with hk | hk
      · exact absurd ((memD k).1 hk i hi) hiC
      obtain ⟨hkF, hkD, hkr⟩ := mem_filter.1 hk
      rw [z_out y c k i hkD hkr hi hiC, z_out y' c k i hkD (hr k hkF hkD ▸ hkr) hi hiC,
        hy k hkF i hi]
    have hcond : (∀ k ∈ F, k ∈ D → s ω k (y k) = g k)
        = (∀ k ∈ F, k ∈ D → s ω k (y' k) = g k) :=
      propext (forall₂_congr fun k hk => by rw [hs k hk])
    simp only [hm, hcond]
  · have := mP univ (fun _ => x) g
    rw [marg_univ] at this
    rw [this]
    have zx : ∀ k i, sees k i → z (fun _ => x) (r x) i = x i := by
      intro k i hi
      by_cases hiC : C i
      · rw [z_C _ _ _ hiC, r_C _ _ hiC]
      have hkD : k ∉ D := fun h => hiC ((memD k).1 h i hi)
      exact z_out (fun _ => x) (r x) k i hkD rfl hi hiC
    have κz : ∀ (G : Finset V) g, marg G (κ (z (fun _ => x) (r x))) g = marg G (κ x) g :=
      fun G g => hκ.2 G _ _ (fun k _ i hi => zx k i hi) g
    have prodE : ∀ ω, (∏ c, marg (univ.filter fun k => k ∉ D ∧ r x = c) (ν ω c fun _ => x) g)
        = marg (univ.filter fun k => k ∉ D) (ν ω (r x) fun _ => x) g := by
      intro ω
      rw [Fintype.prod_eq_single (r x)]
      · simp
      · intro c hc
        have : (univ.filter fun k : V => k ∉ D ∧ r x = c) = ∅ := by
          rw [filter_eq_empty_iff]; exact fun k _ h => hc h.2.symm
        rw [this, marg_empty, ν1]
    have cond : ∀ ω, (∀ k ∈ (univ : Finset V), k ∈ D → s ω k x = g k)
        = (∀ k ∈ D, s ω k x = g k) := fun ω => by simp
    simp only [prodE, cond]
    set N0 := marg D (κ x) g with hN0
    have step : ∀ ω, (μ ω * if ∀ k ∈ D, s ω k x = g k then
          marg (univ.filter fun k => k ∉ D) (ν ω (r x) fun _ => x) g else 0)
        = (if ∀ k ∈ D, s ω k x = g k then μ ω else 0) * (κ x g / N0) := by
      intro ω
      split_ifs with hω
      swap
      · simp
      have eg : ∀ k ∈ D, gc ω (r x) k = g k := fun k hk =>
        (hloc ω k _ _ fun i hi => r_C _ _ ((memD k).1 hk i hi)).trans (hω k hk)
      have hN : N ω (r x) (fun _ => x) = N0 := (marg_congr _ eg).trans (κz D g)
      by_cases hz : N0 = 0
      · have : μ ω = 0 := by
          have hsum := hlaw x g
          rw [← hN0, hz] at hsum
          have := (sum_eq_zero_iff_of_nonneg fun ω _ => by
            split_ifs
            · exact h0 _
            · exact le_rfl).1 hsum ω (mem_univ _)
          rwa [if_pos hω] at this
        rw [this, zero_mul, zero_mul]
      congr 1
      rw [mν ω (r x) (fun _ => x) (univ.filter fun k => k ∉ D) g g
        (disjoint_left.2 fun k hk h => (mem_filter.1 h).2 hk) (hN ▸ hz)
        (fun k hk => (eg k hk).symm) (fun _ _ => rfl), hN]
      have : D ∪ univ.filter (fun k => k ∉ D) = univ := by
        ext k; simp [em]
      rw [this, κz, marg_univ]
    simp only [step]
    rw [← sum_mul, hlaw, ← hN0]
    by_cases hz : N0 = 0
    · have : κ x g = 0 := le_antisymm (hz ▸ le_marg (hκ.1 x).1 g) ((hκ.1 x).1 g)
      rw [this, zero_div, mul_zero]
    · field_simp

/-! ## The structure of relations without the two patterns -/

theorem apart_or_cored (hA : ¬ ObsA sees) (hB : ¬ ObsB sees) : Apart sees ∨ Cored sees := by
  by_cases hap : Apart sees
  · exact Or.inl hap
  refine Or.inr ?_
  have share : ∃ i j p, i ≠ j ∧ sees i p ∧ sees j p := by
    by_contra h
    exact hap fun j k hjk i hj hk => h ⟨j, k, i, hjk, hj, hk⟩
  by_cases nest : ∀ k l : V, (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i)
  · exact ⟨fun _ => True, fun k => Or.inl fun _ _ => trivial, fun k l _ _ => nest k l,
      fun k l _ h => absurd (fun _ _ => trivial) h⟩
  push Not at nest
  obtain ⟨a, b, ⟨u, hau, hbu⟩, ⟨v, hbv, hav⟩⟩ := nest
  have hab : a ≠ b := fun e => hbu (e ▸ hau)
  -- any two nonempty views meet
  have meet : ∀ c d u v, sees c u → sees d v → ∃ w, sees c w ∧ sees d w := by
    intro c d u v hc hd
    by_contra h
    have dis : ∀ w, sees c w → ¬ sees d w := fun w h1 h2 => h ⟨w, h1, h2⟩
    have noboth : ∀ t p q, sees t p → sees c p → sees t q → sees d q → False :=
      fun t p q h1 h2 h3 h4 =>
        hB ⟨t, c, d, p, q, h1, h2, dis p h2, h3, h4, fun h5 => dis q h5 h4⟩
    have c_alone : ∀ t p, t ≠ c → sees t p → ¬ sees c p := fun t p ne h1 h2 =>
      hA ⟨t, c, d, p, v, ne, h1, h2, dis p h2, hd, fun h3 => noboth t p v h1 h2 h3 hd,
        fun h3 => dis v h3 hd⟩
    obtain ⟨i, j, p, ij, hip, hjp⟩ := share
    have hcp : ¬ sees c p := by
      intro hcp
      by_cases hic : i = c
      · exact c_alone j p (fun e => ij (hic.trans e.symm)) hjp hcp
      · exact c_alone i p hic hip hcp
    have out : ∀ t, sees t p → ¬ sees t u := by
      intro t htp htu
      by_cases htc : t = c
      · exact hcp (htc ▸ htp)
      · exact c_alone t u htc htu hc
    exact hA ⟨i, j, c, p, u, ij, hip, hjp, hcp, hc, out i hip, out j hjp⟩
  -- the core
  have core : ∀ a b : V, ∀ u v, sees a u → ¬ sees b u → sees b v → ¬ sees a v →
      ∀ k, ¬ (∀ i, sees a i ∧ sees b i → sees k i) → (∀ i, sees k i → sees a i) →
        ∀ i, sees k i → sees b i := by
    intro a b u v hau hbu hbv hav k hk hka s hs
    by_contra hbs
    push Not at hk
    obtain ⟨p, ⟨hap', hbp⟩, hkp⟩ := hk
    exact hA ⟨a, k, b, s, v, fun e => hkp (e ▸ hap'), hka s hs, hs, hbs, hbv, hav,
      fun h => hav (hka v h)⟩
  have c1 : ∀ k, (∀ i, sees k i → sees a i ∧ sees b i) ∨ (∀ i, sees a i ∧ sees b i → sees k i) := by
    intro k
    by_cases hk : ∀ i, sees a i ∧ sees b i → sees k i
    · exact Or.inr hk
    refine Or.inl fun i hi => ?_
    have hk' := hk
    push Not at hk'
    obtain ⟨p, ⟨hap', hbp⟩, hkp⟩ := hk'
    have un : ∀ t, sees k t → sees a t ∨ sees b t := by
      intro t ht
      by_contra h
      push Not at h
      exact hA ⟨a, b, k, p, t, hab, hap', hbp, hkp, ht, h.1, h.2⟩
    have side : (∀ t, sees k t → sees a t) ∨ (∀ t, sees k t → sees b t) := by
      by_contra h
      push Not at h
      obtain ⟨⟨s, hks, has⟩, ⟨t, hkt, hbt⟩⟩ := h
      exact hB ⟨k, a, b, t, s, hkt, (un t hkt).resolve_right hbt, hbt, hks,
        (un s hks).resolve_left has, has⟩
    rcases side with h | h
    · exact ⟨h i hi, core a b u v hau hbu hbv hav k hk h i hi⟩
    · exact ⟨core b a v u hbv hav hau hbu k (fun H => hk fun i hi => H i ⟨hi.2, hi.1⟩) h i hi,
        h i hi⟩
  refine ⟨fun i => sees a i ∧ sees b i, c1, fun k l hk hl => ?_, fun k l hkl hk hl s hks hls => ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨⟨s, hks, hls⟩, ⟨t, hlt, hkt⟩⟩ := h
    exact hB ⟨a, k, l, s, t, (hk s hks).1, hks, hls, (hl t hlt).1, hlt, hkt⟩
  have Ck := (c1 k).resolve_left hk
  have Cl := (c1 l).resolve_left hl
  -- a petal pair with a common hat outside the core
  have petal : ∀ a b : V, ∀ u v, sees a u → ¬ sees b u → sees b v → ¬ sees a v →
      (∀ i, sees a i ∧ sees b i → sees k i) → (∀ i, sees a i ∧ sees b i → sees l i) →
      ¬ sees a s → False := by
    intro a b u v hau hbu hbv hav Ck Cl has
    have cov : ∀ t, sees a t → sees k t ∨ sees l t := by
      intro t ht
      by_contra h
      push Not at h
      exact hA ⟨k, l, a, s, t, hkl, hks, hls, has, ht, h.1, h.2⟩
    have side : (∀ t, sees a t → sees k t) ∨ (∀ t, sees a t → sees l t) := by
      by_contra h
      push Not at h
      obtain ⟨⟨p, hap', hkp⟩, ⟨q, haq, hlq⟩⟩ := h
      exact hB ⟨a, k, l, q, p, haq, (cov q haq).resolve_right hlq, hlq, hap',
        (cov p hap').resolve_left hkp, hkp⟩
    have finish : ∀ m, sees m s → (∀ t, sees a t → sees m t) → False := by
      intro m hms ham
      by_cases hbm : ∀ t, sees b t → sees m t
      · exact hB ⟨m, a, b, u, v, ham u hau, hau, hbu, hbm v hbv, hbv, hav⟩
      push Not at hbm
      obtain ⟨t, hbt, hmt⟩ := hbm
      exact hA ⟨a, m, b, u, t, fun e => has (e ▸ hms), hau, ham u hau, hbu, hbt,
        fun h => hmt (ham t h), hmt⟩
    rcases side with h | h
    · exact finish k hks h
    · exact finish l hls h
  by_contra hs
  rcases not_and_or.1 hs with h | h
  · exact petal a b u v hau hbu hbv hav Ck Cl h
  · exact petal b a v u hbv hav hau hbu (fun i hi => Ck i ⟨hi.2, hi.1⟩)
      (fun i hi => Cl i ⟨hi.2, hi.1⟩) h

/-! ## The characterisation -/

/-- **Every model extends exactly when neither three-player pattern occurs.** -/
theorem extendable_iff_no_obstruction : Extendable sees ↔ ¬ ObsA sees ∧ ¬ ObsB sees := by
  constructor
  · intro h
    exact ⟨fun a => not_extendable_of_obsA sees a h, fun b => not_extendable_of_obsB sees b h⟩
  · rintro ⟨a, b⟩
    rcases apart_or_cored sees a b with h | h
    · exact extendable_of_apart sees h
    · exact extendable_of_cored sees h

/-- **Every model extends exactly when the views are disjoint or cored.** -/
theorem extendable_iff_apart_or_cored : Extendable sees ↔ Apart sees ∨ Cored sees := by
  constructor
  · intro h
    have := (extendable_iff_no_obstruction sees).1 h
    exact apart_or_cored sees this.1 this.2
  · rintro (h | h)
    · exact extendable_of_apart sees h
    · exact extendable_of_cored sees h

end R6.H6L.Extend

/-! ## Statements, with every definition written out -/

namespace R6.H6L.ExtendReader

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] (sees : V → V → Prop)

/-- The chance, under the weights `p`, that the guesses of the players in `F` are those of `g`. -/
noncomputable def marg (F : Finset V) (p : (V → Bool) → ℝ) (g : V → Bool) : ℝ :=
  ∑ h ∈ univ.filter (fun h : V → Bool => ∀ j ∈ F, h j = g j), p h

/-- `p` is a probability distribution of joint guesses. -/
def IsLaw (p : (V → Bool) → ℝ) : Prop := (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1

/-- A no-signalling model on true colourings. -/
def NoSig (κ : (V → Bool) → (V → Bool) → ℝ) : Prop :=
  (∀ x, IsLaw (κ x)) ∧ ∀ (F : Finset V) (x y : V → Bool),
    (∀ j ∈ F, ∀ i, sees j i → x i = y i) → ∀ g, marg F (κ x) g = marg F (κ y) g

/-- A full box: `y j i` is the colour of hat `i` reported to player `j`. -/
def FullBox (P : (V → V → Bool) → (V → Bool) → ℝ) : Prop :=
  (∀ y, IsLaw (P y)) ∧ ∀ (F : Finset V) (y y' : V → V → Bool),
    (∀ j ∈ F, ∀ i, sees j i → y j i = y' j i) → ∀ g, marg F (P y) g = marg F (P y') g

/-- Every no-signalling model is the restriction of a full box to agreeing reports. -/
def Extendable : Prop :=
  ∀ κ, NoSig sees κ → ∃ P, FullBox sees P ∧ ∀ x g, P (fun _ => x) g = κ x g

/-- Two players share a hat that a third does not see, and the third sees a hat neither sees. -/
def ObsA : Prop := ∃ i j k p q, i ≠ j ∧ sees i p ∧ sees j p ∧ ¬ sees k p ∧
  sees k q ∧ ¬ sees i q ∧ ¬ sees j q

/-- One player `z` sees a hat of `a` that `b` misses and a hat of `b` that `a` misses. -/
def ObsB : Prop := ∃ z a b p q, sees z p ∧ sees a p ∧ ¬ sees b p ∧
  sees z q ∧ sees b q ∧ ¬ sees a q

/-- No hat is seen by two players. -/
def Apart : Prop := ∀ j k, j ≠ k → ∀ i, sees j i → ¬ sees k i

/-- There is a set `C` of hats such that each player sees only hats in `C` or sees all of `C`;
the players of the first kind see nested sets; two other players share no hat outside `C`. -/
def Cored : Prop := ∃ C : V → Prop,
  (∀ k, (∀ i, sees k i → C i) ∨ (∀ i, C i → sees k i)) ∧
  (∀ k l, (∀ i, sees k i → C i) → (∀ i, sees l i → C i) →
    (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i)) ∧
  (∀ k l, k ≠ l → ¬ (∀ i, sees k i → C i) → ¬ (∀ i, sees l i → C i) →
    ∀ i, sees k i → sees l i → C i)

/-- **Every model extends exactly when neither three-player pattern occurs.** -/
theorem extendable_iff_no_obstruction : Extendable sees ↔ ¬ ObsA sees ∧ ¬ ObsB sees :=
  R6.H6L.Extend.extendable_iff_no_obstruction sees

/-- **Every model extends exactly when the views are disjoint or cored.** -/
theorem extendable_iff_apart_or_cored : Extendable sees ↔ Apart sees ∨ Cored sees :=
  R6.H6L.Extend.extendable_iff_apart_or_cored sees

end R6.H6L.ExtendReader

#print axioms R6.H6L.ExtendReader.extendable_iff_no_obstruction
#print axioms R6.H6L.ExtendReader.extendable_iff_apart_or_cored
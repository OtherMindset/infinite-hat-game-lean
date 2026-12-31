import LongTable.P_mya3tedt_gdjhfw

/-!
# Nested views: every no-signalling model is a random strategy

Second of three files on which sight relations let every no-signalling model extend to a full
box. `marg` and `NoSig` are written out in the first file (imported).
-/

set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace R6.H6L.Extend

universe u
variable {V : Type u} [Fintype V] (sees : V → V → Prop)

/-! ## Nested views give a random strategy -/

/-- The marginal of `κ` on the players `D` is produced by a random deterministic strategy. -/
def Local (κ : (V → Bool) → (V → Bool) → ℝ) (D : Finset V) : Prop :=
  ∃ (Ω : Type u) (_ : Fintype Ω) (μ : Ω → ℝ) (s : Ω → V → (V → Bool) → Bool),
    (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1 ∧
    (∀ ω k x y, (∀ i, sees k i → x i = y i) → s ω k x = s ω k y) ∧
    ∀ x g, (∑ ω, if ∀ k ∈ D, s ω k x = g k then μ ω else 0) = marg D (κ x) g

lemma local_empty {κ} (hκ : NoSig sees κ) : Local sees κ ∅ :=
  ⟨PUnit, inferInstance, fun _ => 1, fun _ _ _ => false, fun _ => zero_le_one, by simp,
    fun _ _ _ _ _ => rfl, fun x g => by rw [marg_empty, (hκ.1 x).2]; simp⟩

lemma local_insert {κ} (hκ : NoSig sees κ) {D : Finset V} {a : V} (ha : a ∉ D)
    (hsub : ∀ k ∈ D, ∀ i, sees k i → sees a i) (h : Local sees κ D) :
    Local sees κ (insert a D) := by
  obtain ⟨Ω, _, μ, s, h0, h1, hloc, hlaw⟩ := h
  let res : (V → Bool) → V → Bool := fun x i => if sees a i then x i else false
  have res_a : ∀ x i, sees a i → res x i = x i := fun x i hi => by simp [res, hi]
  let gω : Ω → (V → Bool) → V → Bool := fun ω v k => s ω k v
  let N : Ω → (V → Bool) → ℝ := fun ω v => marg D (κ v) (gω ω v)
  let M : Ω → (V → Bool) → Bool → ℝ := fun ω v b =>
    marg (insert a D) (κ v) (Function.update (gω ω v) a b)
  let q : Ω → (V → Bool) → Bool → ℝ := fun ω v b => if N ω v = 0 then 1 / 2 else M ω v b / N ω v
  have hM : ∀ ω v, ∑ b, M ω v b = N ω v := fun ω v => marg_split ha _ _
  have q0 : ∀ ω v b, 0 ≤ q ω v b := fun ω v b => by
    simp only [q]; split_ifs
    · norm_num
    · exact div_nonneg (marg_nonneg (hκ.1 v).1 _) (marg_nonneg (hκ.1 v).1 _)
  have q1 : ∀ ω v, ∑ b, q ω v b = 1 := fun ω v => by
    simp only [q]; split_ifs with hN
    · simp
    · rw [← sum_div, hM, div_self hN]
  have tot : ∀ ω, ∑ t : (V → Bool) → Bool, ∏ v, q ω v (t v) = 1 := fun ω => by
    rw [← Fintype.prod_sum (fun v b => q ω v b)]
    exact prod_eq_one fun v _ => q1 ω v
  have one : ∀ ω v0 b,
      (∑ t : (V → Bool) → Bool, if t v0 = b then ∏ v, q ω v (t v) else 0) = q ω v0 b := by
    intro ω v0 b
    let f : (V → Bool) → Bool → ℝ := fun v b' =>
      q ω v b' * (if v = v0 then (if b' = b then 1 else 0) else 1)
    have e1 : ∀ t : (V → Bool) → Bool,
        (if t v0 = b then ∏ v, q ω v (t v) else 0) = ∏ v, f v (t v) := by
      intro t
      simp only [f, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
      split_ifs <;> simp
    have e2 : ∀ v, ∑ b', f v b' = if v = v0 then q ω v0 b else 1 := by
      intro v
      by_cases hv : v = v0
      · subst hv
        rw [if_pos rfl, sum_eq_single b]
        · simp [f]
        · intro c _ hc; simp [f, hc]
        · simp
      · rw [if_neg hv, ← q1 ω v]
        exact sum_congr rfl fun c _ => by simp [f, hv]
    simp only [e1]
    rw [← Fintype.prod_sum f]
    simp only [e2, prod_ite_eq', mem_univ, if_true]
  refine ⟨Ω × ((V → Bool) → Bool), inferInstance, fun w => μ w.1 * ∏ v, q w.1 v (w.2 v),
    fun w k x => if k = a then w.2 (res x) else s w.1 k x,
    fun w => mul_nonneg (h0 _) (prod_nonneg fun v _ => q0 _ _ _), ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, tot, mul_one, h1]
  · intro w k x y hxy
    by_cases hk : k = a
    · subst hk
      have : res x = res y := funext fun i => by
        by_cases hi : sees k i
        · rw [res_a _ _ hi, res_a _ _ hi, hxy i hi]
        · simp [res, hi]
      simp [this]
    · simp only [if_neg hk]; exact hloc _ _ _ _ hxy
  · intro x g
    have ev : ∀ (ω : Ω) (t : (V → Bool) → Bool),
        (∀ k ∈ insert a D, (if k = a then t (res x) else s ω k x) = g k) ↔
          (∀ k ∈ D, s ω k x = g k) ∧ t (res x) = g a := by
      intro ω t
      rw [forall_mem_insert, if_pos rfl, and_comm]
      refine and_congr_left' (forall₂_congr fun k hk => ?_)
      rw [if_neg (fun e : k = a => ha (e ▸ hk))]
    have inner : ∀ ω, (∑ t : (V → Bool) → Bool,
          if ∀ k ∈ insert a D, (if k = a then t (res x) else s ω k x) = g k
          then μ ω * ∏ v, q ω v (t v) else 0)
        = if ∀ k ∈ D, s ω k x = g k then μ ω * q ω (res x) (g a) else 0 := by
      intro ω
      simp only [ev, ite_and]
      split_ifs
      · rw [← one ω (res x) (g a), mul_sum]
        simp only [mul_ite, mul_zero]
      · simp
    rw [Fintype.sum_prod_type]
    simp only [inner]
    have mD : marg D (κ (res x)) g = marg D (κ x) g :=
      hκ.2 D _ _ (fun k hk i hi => res_a _ _ (hsub k hk i hi)) g
    have mI : marg (insert a D) (κ (res x)) g = marg (insert a D) (κ x) g := by
      refine hκ.2 _ _ _ (fun k hk i hi => res_a _ _ ?_) g
      rcases mem_insert.1 hk with rfl | hk
      · exact hi
      · exact hsub k hk i hi
    have val : ∀ ω, (∀ k ∈ D, s ω k x = g k) →
        N ω (res x) = marg D (κ x) g ∧ M ω (res x) (g a) = marg (insert a D) (κ x) g := by
      intro ω hω
      have e : ∀ k ∈ D, gω ω (res x) k = g k := fun k hk =>
        (hloc ω k _ _ fun i hi => res_a _ _ (hsub k hk i hi)).trans (hω k hk)
      refine ⟨(marg_congr _ e).trans mD, (marg_congr _ ?_).trans mI⟩
      intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · rw [Function.update_self]
      · rw [Function.update_of_ne (fun e : k = a => ha (e ▸ hk))]; exact e k hk
    have le : marg (insert a D) (κ x) g ≤ marg D (κ x) g := by
      rw [← marg_split ha (κ x) g, Fintype.sum_bool]
      have n := fun b => marg_nonneg (F := insert a D) (hκ.1 x).1 (Function.update g a b)
      cases hg : g a
      · have : Function.update g a false = g := by rw [← hg, Function.update_eq_self]
        rw [this]; linarith [n true]
      · have : Function.update g a true = g := by rw [← hg, Function.update_eq_self]
        rw [this]; linarith [n false]
    set N0 := marg D (κ x) g with hN0
    set M0 := marg (insert a D) (κ x) g with hM0
    have step : ∀ ω, (if ∀ k ∈ D, s ω k x = g k then μ ω * q ω (res x) (g a) else 0)
        = (if ∀ k ∈ D, s ω k x = g k then μ ω else 0) * (if N0 = 0 then 1/2 else M0 / N0) := by
      intro ω
      split_ifs with hω hz hz
      · simp only [q, (val ω hω).1, if_pos hz]
      · simp only [q, (val ω hω).1, (val ω hω).2, if_neg hz]
      · simp
      · simp
    simp only [step]
    rw [← sum_mul, hlaw, ← hN0]
    split_ifs with hz
    · have : M0 = 0 := le_antisymm (hz ▸ le) (marg_nonneg (hκ.1 x).1 _)
      rw [hz, this, zero_mul]
    · field_simp

lemma local_chain {κ} (hκ : NoSig sees κ) (D : Finset V)
    (hc : ∀ k ∈ D, ∀ l ∈ D, (∀ i, sees k i → sees l i) ∨ (∀ i, sees l i → sees k i)) :
    Local sees κ D := by
  induction D using Finset.induction_on_max_value
      (fun k => (univ.filter fun i => sees k i).card) with
  | empty => exact local_empty sees hκ
  | insert a D ha hmax ih =>
    refine local_insert sees hκ ha (fun k hk i hi => ?_)
      (ih fun k hk l hl => hc k (mem_insert_of_mem hk) l (mem_insert_of_mem hl))
    rcases hc a (mem_insert_self _ _) k (mem_insert_of_mem hk) with h | h
    · have sub : (univ.filter fun i => sees a i) ⊆ univ.filter fun i => sees k i :=
        fun i hi => by
          simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact h i hi
      have e := eq_of_subset_of_card_le sub (hmax k hk)
      have : i ∈ univ.filter fun i => sees a i := by rw [e]; simpa using hi
      simpa using this
    · exact h i hi

end R6.H6L.Extend

#print axioms R6.H6L.Extend.local_chain
import Mathlib.Logic.Encodable.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
An enumeration adapted to arbitrarily large mutual cliques: the players can be listed so that
there are disjoint cliques `B k` and prefixes of length `n k` of which `B k` fills three quarters.
-/

namespace R3.H3L.Enum

open scoped Classical

theorem exists_block_enumeration {V : Type*} [Countable V] [Infinite V] (adj : V → V → Prop)
    (h : ∀ N : ℕ, ∃ C : Finset V, N ≤ C.card ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → adj i j) :
    ∃ (u : ℕ → V) (B : ℕ → Finset V) (n : ℕ → ℕ), Function.Bijective u ∧ StrictMono n ∧
      (∀ k l, k ≠ l → Disjoint (B k) (B l)) ∧
      (∀ k, ∀ i ∈ B k, ∀ j ∈ B k, i ≠ j → adj i j) ∧
      (∀ k, ∀ i ∈ B k, ∃ m < n k, u m = i) ∧
      ∀ k, 4 * (n k - (B k).card) ≤ n k := by
  classical
  have : Nonempty V := ⟨Infinite.natEmbedding V 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat V
  -- cliques of every size off any finite set
  have off : ∀ (T : Finset V) (N : ℕ), ∃ C : Finset V, N ≤ C.card ∧ Disjoint C T ∧
      ∀ i ∈ C, ∀ j ∈ C, i ≠ j → adj i j := by
    intro T N
    obtain ⟨C, hC, hadj⟩ := h (N + T.card)
    refine ⟨C \ T, ?_, Finset.sdiff_disjoint, fun i hi j hj =>
      hadj i (Finset.mem_sdiff.1 hi).1 j (Finset.mem_sdiff.1 hj).1⟩
    have := Finset.le_card_sdiff T C
    omega
  choose C hCcard hCdisj hCadj using off
  have miss : ∀ L : List V, ∃ t, e t ∉ L := by
    intro L
    by_contra hc
    push Not at hc
    have : Finite V := Finite.of_surjective (fun x : {x // x ∈ L.toFinset} => (x : V))
      fun v => by
        obtain ⟨t, ht⟩ := he v
        exact ⟨⟨v, by simpa [ht] using hc t⟩, rfl⟩
    exact not_finite V
  let a : List V → V := fun L => e (sInf {t | e t ∉ L})
  let blk : List V → Finset V := fun L =>
    C (insert (a L) L.toFinset) (3 * (L.length + 1))
  let step : List V → List V := fun L => L ++ a L :: (blk L).toList
  let L : ℕ → List V := fun k => Nat.rec [] (fun _ l => step l) k
  have Ls : ∀ k, L (k + 1) = L k ++ a (L k) :: (blk (L k)).toList := fun k => rfl
  have ha : ∀ l, a l ∉ l := fun l => Nat.sInf_mem (s := {t | e t ∉ l}) (miss l)
  have hblk : ∀ l, ∀ x ∈ blk l, x ≠ a l ∧ x ∉ l := by
    intro l x hx
    have := Finset.disjoint_left.1 (hCdisj (insert (a l) l.toFinset) (3 * (l.length + 1))) hx
    simpa using this
  have nd : ∀ k, (L k).Nodup := by
    intro k
    induction k with
    | zero => exact List.nodup_nil
    | succ k ih =>
      rw [Ls, List.nodup_append]
      refine ⟨ih, List.nodup_cons.2 ⟨fun hm => ?_, Finset.nodup_toList _⟩, ?_⟩
      · exact (hblk _ _ (Finset.mem_toList.1 hm)).1 rfl
      · intro x hx y hy hxy
        subst hxy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ha _ hx
        · exact (hblk _ _ (Finset.mem_toList.1 hy)).2 hx
  have len : ∀ k, (L (k + 1)).length = (L k).length + 1 + (blk (L k)).card := by
    intro k
    rw [Ls, List.length_append, List.length_cons, Finset.length_toList]
    omega
  have mono : StrictMono fun k => (L k).length :=
    strictMono_nat_of_lt_succ fun k => by rw [len]; omega
  have pre : ∀ k l, k ≤ l → L k <+: L l := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ l _ ih => exact ih.trans (by rw [Ls]; exact List.prefix_append _ _)
  have long : ∀ m, m < (L (m + 1)).length := fun m => mono.le_apply (x := m + 1)
  let u : ℕ → V := fun m => (L (m + 1))[m]'(long m)
  have hu : ∀ k m (hm : m < (L k).length), u m = (L k)[m] := by
    intro k m hm
    rcases le_total k (m + 1) with h' | h'
    · exact ((pre _ _ h').getElem hm).symm
    · exact (pre _ _ h').getElem (long m)
  have all : ∀ k, ∀ s < k, e s ∈ L k := by
    intro k
    induction k with
    | zero => intro s hs; omega
    | succ k ih =>
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | rfl
      · exact (pre k (k + 1) (by omega)).subset (ih s h')
      · rcases Classical.em (e s ∈ L s) with hm | hm
        · exact (pre s (s + 1) (by omega)).subset hm
        · have haL : a (L s) = e s := by
            have h1 : ¬ sInf {t | e t ∉ L s} < s := fun h' => ha (L s) (ih _ h')
            have h2 : sInf {t | e t ∉ L s} ≤ s := Nat.sInf_le hm
            exact congrArg e (le_antisymm h2 (not_lt.1 h1))
          rw [Ls, haL]
          exact List.mem_append_right _ List.mem_cons_self
  have memu : ∀ k, ∀ x ∈ L k, ∃ m < (L k).length, u m = x := by
    intro k x hx
    obtain ⟨m, hm, hx⟩ := List.getElem_of_mem hx
    exact ⟨m, hm, (hu k m hm).trans hx⟩
  have inj : Function.Injective u := by
    intro m m' hmm
    let N := max m m' + 1
    have h1 : m < (L N).length := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left m m'))
      (mono.le_apply (x := N))
    have h2 : m' < (L N).length := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right m m'))
      (mono.le_apply (x := N))
    rw [hu N m h1, hu N m' h2] at hmm
    exact (nd N).getElem_inj_iff.1 hmm
  have surj : Function.Surjective u := by
    intro v
    obtain ⟨t, ht⟩ := he v
    have := all (t + 1) t (Nat.lt_succ_self _)
    rw [ht] at this
    obtain ⟨m, -, hm⟩ := memu (t + 1) v this
    exact ⟨m, hm⟩
  have sub : ∀ k, ∀ x ∈ blk (L k), x ∈ L (k + 1) := by
    intro k x hx
    rw [Ls]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (Finset.mem_toList.2 hx))
  have dis : ∀ k l, k < l → Disjoint (blk (L k)) (blk (L l)) := by
    intro k l hkl
    refine Finset.disjoint_left.2 fun x hk hl => ?_
    exact (hblk _ _ hl).2 ((pre (k + 1) l hkl).subset (sub k x hk))
  refine ⟨u, fun k => blk (L k), fun k => (L (k + 1)).length, ⟨inj, surj⟩,
    fun k l hkl => mono (Nat.succ_lt_succ hkl), fun k l hkl => ?_, fun k => hCadj _ _,
    fun k x hx => memu (k + 1) x (sub k x hx), fun k => ?_⟩
  · rcases lt_or_gt_of_ne hkl with h' | h'
    · exact dis _ _ h'
    · exact (dis _ _ h').symm
  · have h3 : 3 * ((L k).length + 1) ≤ (blk (L k)).card := hCcard _ _
    have := len k
    change 4 * ((L (k + 1)).length - (blk (L k)).card) ≤ (L (k + 1)).length
    omega

/-- The statement in the form requested: each block lies in the image of the first `n k` indices. -/
theorem exists_block_enumeration_image {V : Type*} [DecidableEq V] [Countable V] [Infinite V]
    (adj : V → V → Prop)
    (h : ∀ N : ℕ, ∃ C : Finset V, N ≤ C.card ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → adj i j) :
    ∃ (u : ℕ → V) (B : ℕ → Finset V) (n : ℕ → ℕ), Function.Bijective u ∧ StrictMono n ∧
      (∀ k l, k ≠ l → Disjoint (B k) (B l)) ∧
      (∀ k, ∀ i ∈ B k, ∀ j ∈ B k, i ≠ j → adj i j) ∧
      (∀ k, B k ⊆ (Finset.range (n k)).image u) ∧
      ∀ k, 4 * (n k - (B k).card) ≤ n k := by
  obtain ⟨u, B, n, h1, h2, h3, h4, h5, h6⟩ := exists_block_enumeration adj h
  refine ⟨u, B, n, h1, h2, h3, h4, fun k x hx => ?_, h6⟩
  obtain ⟨m, hm, rfl⟩ := h5 k x hx
  exact Finset.mem_image_of_mem u (Finset.mem_range.2 hm)

/-- Non-vacuity: the complete relation on `ℕ` satisfies the hypothesis. -/
theorem hypotheses_satisfiable : ∃ adj : ℕ → ℕ → Prop,
    ∀ N : ℕ, ∃ C : Finset ℕ, N ≤ C.card ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → adj i j :=
  ⟨fun _ _ => True, fun N => ⟨Finset.range N, by simp, fun _ _ _ _ _ => trivial⟩⟩

end R3.H3L.Enum

#print axioms R3.H3L.Enum.exists_block_enumeration_image
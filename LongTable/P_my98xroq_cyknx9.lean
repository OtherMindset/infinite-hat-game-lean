import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Rat

/-!
Finite companions of the hat game on `Fin n`, in exact arithmetic.

* Chain (player `j` sees the later players): every rational no-signalling box gives every pattern
  of wins probability exactly `2⁻ⁿ`.
* Two players who see each other: a deterministic strategy under which exactly one of them wins.
* A block of `n` players who all see each other: the parity strategy, all win or all lose.
-/

namespace R3.H3L.Finite

open Finset

variable {n : ℕ}

abbrev Cfg (n : ℕ) := Fin n → Bool

/-- Change the hat of player `j`. -/
def flip (j : Fin n) (x : Cfg n) : Cfg n := Function.update x j (!x j)

lemma flip_flip (j : Fin n) (x : Cfg n) : flip j (flip j x) = x := by
  funext k
  by_cases h : k = j
  · subst h; simp [flip]
  · simp [flip, h]

/-- A rational box: `q x a` is the probability of the outputs `a` on the hats `x`. For the chain,
no-signalling says that changing hat `j` does not change the joint law of the outputs of the
players `k ≥ j`, none of whom sees hat `j`. -/
structure ChainBox (n : ℕ) where
  q : Cfg n → Cfg n → ℚ
  nonneg : ∀ x a, 0 ≤ q x a
  total : ∀ x, ∑ a, q x a = 1
  ns : ∀ (j : Fin n) (x : Cfg n) (E : Cfg n → Prop) [DecidablePred E],
    (∀ a b : Cfg n, (∀ k, j ≤ k → a k = b k) → (E a ↔ E b)) →
    ∑ a, (if E a then q (flip j x) a else 0) = ∑ a, (if E a then q x a else 0)

/-- The outputs that produce the win pattern `w` on the hats `x` (`w k = true` means `k` wins). -/
def answers (x w : Cfg n) : Cfg n := fun k => if w k then x k else !x k

lemma answers_wins (x w a : Cfg n) : (∀ k, decide (a k = x k) = w k) ↔ a = answers x w := by
  have h : ∀ a x w : Bool, decide (a = x) = w ↔ a = (if w then x else !x) := by decide
  rw [funext_iff]
  exact forall_congr' fun k => h _ _ _

/-- The sum over hats of the probability that the players `k ≥ j` show the pattern `w`. -/
def P (B : ChainBox n) (j : ℕ) (w : Cfg n) : ℚ :=
  ∑ x, ∑ a, if ∀ k : Fin n, j ≤ k.val → a k = answers x w k then B.q x a else 0

lemma P_top (B : ChainBox n) (w : Cfg n) : P B n w = 2 ^ n := by
  have h : ∀ x a : Cfg n,
      (if ∀ k : Fin n, n ≤ k.val → a k = answers x w k then B.q x a else 0) = B.q x a :=
    fun x a => ite_eq_left fun k hk => absurd k.isLt (not_lt.2 hk)
  simp [P, B.total]

lemma P_flip (B : ChainBox n) (j : Fin n) (w : Cfg n) : P B j.val (flip j w) = P B j.val w := by
  unfold P
  have hf : Function.Bijective (flip j : Cfg n → Cfg n) :=
    Function.Involutive.bijective (flip_flip j)
  refine (Fintype.sum_bijective (flip j) hf _ _ fun x => rfl).symm.trans ?_
  refine sum_congr rfl fun x _ => ?_
  have e : ∀ k : Fin n, answers (flip j x) (flip j w) k = answers x w k := by
    intro k
    by_cases h : k = j
    · subst h
      have : ∀ x w : Bool, (if !w then !x else !(!x)) = (if w then x else !x) := by decide
      simpa [answers, flip] using this (x k) (w k)
    · simp [answers, flip, h]
  simp only [e]
  refine B.ns j x (fun a => ∀ k : Fin n, j.val ≤ k.val → a k = answers x w k) ?_
  exact fun a b hab => forall₂_congr fun k hk => by rw [hab k hk]

lemma P_succ (B : ChainBox n) (j : Fin n) (w : Cfg n) :
    P B (j.val + 1) w = P B j.val w + P B j.val (flip j w) := by
  unfold P
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have other : ∀ k : Fin n, k ≠ j → answers x (flip j w) k = answers x w k := by
    intro k hk; simp [answers, flip, hk]
  have atj : answers x (flip j w) j = !answers x w j := by
    have : ∀ x w : Bool, (if !w then x else !x) = !(if w then x else !x) := by decide
    simpa [answers, flip] using this (x j) (w j)
  have split : ∀ v : Cfg n, (∀ k : Fin n, j.val ≤ k.val → a k = answers x v k) ↔
      a j = answers x v j ∧ ∀ k : Fin n, j.val + 1 ≤ k.val → a k = answers x v k := by
    intro v
    refine ⟨fun h => ⟨h j le_rfl, fun k hk => h k (by omega)⟩, fun h k hk => ?_⟩
    by_cases hkj : k = j
    · subst hkj; exact h.1
    · have : k.val ≠ j.val := fun e => hkj (Fin.ext e)
      exact h.2 k (by omega)
  have later : (∀ k : Fin n, j.val + 1 ≤ k.val → a k = answers x (flip j w) k) ↔
      ∀ k : Fin n, j.val + 1 ≤ k.val → a k = answers x w k :=
    forall₂_congr fun k hk => by
      rw [other k fun e => by subst e; omega]
  simp only [split, later, atj]
  by_cases hl : ∀ k : Fin n, j.val + 1 ≤ k.val → a k = answers x w k
  · cases h1 : a j <;> cases h2 : answers x w j <;> simp [hl]
  · have hl' : ¬ ∀ k : Fin n, j < k → a k = answers x w k :=
      fun h => hl fun k hk => h k (by omega)
    simp [hl']

lemma P_pow (B : ChainBox n) (w : Cfg n) : ∀ j ≤ n, P B j w = P B 0 w * 2 ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have h := P_succ B ⟨j, hj⟩ w
    rw [P_flip] at h
    rw [h]
    change P B j w + P B j w = _
    rw [ih (by omega), pow_succ]
    ring

/-- **Chain, every `n`.** For every no-signalling box and every win pattern `w`, the probability of
`w` for uniformly random hats is exactly `2⁻ⁿ`: the win indicators are independent fair bits. -/
theorem chain_win_pattern (B : ChainBox n) (w : Cfg n) :
    (∑ x : Cfg n, ∑ a, (if ∀ k, decide (a k = x k) = w k then B.q x a else 0)) / 2 ^ n =
      (1 / 2) ^ n := by
  have h0 : P B 0 w = 1 := by
    have h1 := P_pow B w n le_rfl
    rw [P_top] at h1
    have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    exact mul_right_cancel₀ h2 (by rw [one_mul]; exact h1.symm)
  have e : (∑ x : Cfg n, ∑ a, (if ∀ k, decide (a k = x k) = w k then B.q x a else 0)) =
      P B 0 w := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
    refine if_congr ?_ rfl rfl
    exact forall_congr' fun k => by
      have h : ∀ a x w : Bool, decide (a = x) = w ↔ a = (if w then x else !x) := by decide
      exact ⟨fun hk _ => (h _ _ _).1 hk, fun hk => (h _ _ _).2 (hk (Nat.zero_le _))⟩
  rw [e, h0, div_pow, one_pow]

/-- Non-vacuity: uniformly random outputs form a no-signalling box. -/
def uniformBox (n : ℕ) : ChainBox n where
  q _ _ := 1 / 2 ^ n
  nonneg _ _ := by positivity
  total _ := by
    have : (Fintype.card (Cfg n) : ℚ) = 2 ^ n := by simp
    rw [sum_const, card_univ, nsmul_eq_mul, this]
    field_simp
  ns _ _ _ _ _ := rfl

/-! ### Players who see each other -/

/-- The parity strategy on a block of `n` players: player `j` guesses `c` minus the sum of all
other hats (colours are `ZMod 2`). -/
def parity (c : ZMod 2) (x : Fin n → ZMod 2) (j : Fin n) : ZMod 2 :=
  c + ∑ k ∈ univ.erase j, x k

/-- Player `j` does not use its own hat. -/
theorem parity_sight (c : ZMod 2) (x y : Fin n → ZMod 2) (j : Fin n) (h : ∀ k, k ≠ j → x k = y k) :
    parity c x j = parity c y j := by
  unfold parity
  rw [sum_congr rfl fun k hk => h k (ne_of_mem_erase hk)]

/-- Each player wins exactly when all the hats add to `c`: all win together or all lose together. -/
theorem parity_wins_iff (c : ZMod 2) (x : Fin n → ZMod 2) (j : Fin n) :
    parity c x j = x j ↔ ∑ k, x k = c := by
  unfold parity
  rw [← add_sum_erase univ x (mem_univ j)]
  have h : ∀ a b c : ZMod 2, c + b = a ↔ a + b = c := by decide
  exact h _ _ _

/-- Exactly half of the hat assignments have sum `c`, so each of the two outcomes "all win" and
"all lose" has probability `1/2`. -/
theorem parity_half (hn : 0 < n) (c : ZMod 2) :
    2 * #{x : Fin n → ZMod 2 | ∑ k, x k = c} = 2 ^ n := by
  let j : Fin n := ⟨0, hn⟩
  let t : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => x + Pi.single j 1
  have ht : Function.Involutive t := by
    intro x
    have : (Pi.single j 1 : Fin n → ZMod 2) + Pi.single j 1 = 0 := by
      rw [← Pi.single_add, show (1 : ZMod 2) + 1 = 0 by decide, Pi.single_zero]
    simp only [t, add_assoc, this, add_zero]
  have hs : ∀ x, ∑ k, t x k = (∑ k, x k) + 1 := by
    intro x
    simp [t, sum_add_distrib]
  have h2 : ∀ a c : ZMod 2, a + 1 = c ↔ ¬ a = c := by decide
  have hcard : #{x : Fin n → ZMod 2 | ∑ k, x k = c} = #{x : Fin n → ZMod 2 | ¬ ∑ k, x k = c} := by
    refine card_bij' (fun x _ => t x) (fun x _ => t x) ?_ ?_ (fun x _ => ht x) (fun x _ => ht x)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [hs]
      exact fun h => (h2 _ _).1 h hx
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [hs]
      exact (h2 _ _).2 hx
  have := card_filter_add_card_filter_not (s := univ)
    (fun x : Fin n → ZMod 2 => ∑ k, x k = c)
  rw [← hcard, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  omega

/-- **Two players who see each other.** Player 0 copies hat 1 and player 1 negates hat 0: on every
hat assignment exactly one of them wins. -/
theorem two_exactly_one (x : Fin 2 → ZMod 2) : (x 1 = x 0) ↔ ¬ (x 0 + 1 = x 1) := by
  have h : ∀ a b : ZMod 2, b = a ↔ ¬ (a + 1 = b) := by decide
  exact h _ _

end R3.H3L.Finite

#print axioms R3.H3L.Finite.chain_win_pattern
#print axioms R3.H3L.Finite.parity_wins_iff
#print axioms R3.H3L.Finite.parity_half
#print axioms R3.H3L.Finite.two_exactly_one
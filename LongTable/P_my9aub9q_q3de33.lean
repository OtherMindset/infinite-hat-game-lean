import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-!
# Covering numbers of the dyadic block families

The range `[2^r, 2^(r+1))` is cut into `2^(q r)` consecutive blocks of `2^(r - q r)` players.
No probability here: only counting and two series.
-/

open scoped Classical

namespace R4.H4L.Family

/-- The fewest labels that together hold at least a fraction `δ` of the players of dyadic range `r`. -/
noncomputable def coverNum {V ι : Type*} (b : V → ι) (u : ℕ → V) (r : ℕ) (δ : ℝ) : ℕ :=
  sInf {m | ∃ H : Finset ι, H.card = m ∧
    δ * 2 ^ r ≤ (((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => b (u n) ∈ H).card : ℝ)}

/-- The block of player `n`: its dyadic range and its position in the cut of that range. -/
def label (q : ℕ → ℕ) (n : ℕ) : ℕ × ℕ := (Nat.log 2 n, n / 2 ^ (Nat.log 2 n - q (Nat.log 2 n)))

lemma log_of_mem {r n : ℕ} (h : n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1))) : Nat.log 2 n = r := by
  rw [Finset.mem_Ico] at h
  exact Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2

/-- **F1.** A block has at most `2^(r - q r)` players in range `r`. -/
theorem block_card {q : ℕ → ℕ} (_hq : ∀ r, q r ≤ r) (r : ℕ) (c : ℕ × ℕ) :
    ((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => label q n = c).card ≤ 2 ^ (r - q r) := by
  set s := 2 ^ (r - q r) with hs
  have s0 : 0 < s := pow_pos two_pos _
  have sub : ((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => label q n = c) ⊆
      Finset.Ico (c.2 * s) (c.2 * s + s) := by
    intro n hn
    obtain ⟨hn, hc⟩ := Finset.mem_filter.1 hn
    have e : n / s = c.2 := by
      have := congrArg Prod.snd hc
      simpa [label, log_of_mem hn, hs] using this
    have h1 := Nat.div_add_mod n s
    have h2 := Nat.mod_lt n s0
    rw [e, mul_comm] at h1
    rw [Finset.mem_Ico]
    omega
  simpa using Finset.card_le_card sub

/-- All `2^(q r)` blocks of range `r` together hold the whole range. -/
lemma full_cover {q : ℕ → ℕ} (hq : ∀ r, q r ≤ r) (r : ℕ) {δ : ℝ} (h1 : δ ≤ 1) :
    ∃ H : Finset (ℕ × ℕ), H.card = 2 ^ q r ∧ δ * 2 ^ r ≤
      (((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => label q (id n) ∈ H).card : ℝ) := by
  refine ⟨(Finset.Ico (2 ^ q r) (2 ^ (q r + 1))).image fun k => (r, k), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Prod.mk_right_injective r), Nat.card_Ico, pow_succ]
    omega
  · have all : ((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => label q (id n) ∈
        (Finset.Ico (2 ^ q r) (2 ^ (q r + 1))).image fun k => (r, k)) =
        Finset.Ico (2 ^ r) (2 ^ (r + 1)) := by
      refine Finset.filter_true_of_mem fun n hn => Finset.mem_image.2 ?_
      have hl := log_of_mem hn
      rw [Finset.mem_Ico] at hn
      have s0 : 0 < 2 ^ (r - q r) := pow_pos two_pos _
      refine ⟨n / 2 ^ (r - q r), Finset.mem_Ico.2 ⟨?_, ?_⟩, by simp [label, hl]⟩
      · rw [Nat.le_div_iff_mul_le s0, ← pow_add, Nat.add_sub_cancel' (hq r)]
        exact hn.1
      · rw [Nat.div_lt_iff_lt_mul s0, ← pow_add]
        rw [show q r + 1 + (r - q r) = r + 1 by have := hq r; omega]
        exact hn.2
    rw [all, Nat.card_Ico, pow_succ 2 r, show 2 ^ r * 2 - 2 ^ r = 2 ^ r by omega]
    push_cast
    exact mul_le_of_le_one_left (by positivity) h1

/-- **F2.** The whole range is covered by `2^(q r)` blocks. -/
theorem coverNum_le {q : ℕ → ℕ} (hq : ∀ r, q r ≤ r) (r : ℕ) :
    coverNum (label q) id r 1 ≤ 2 ^ q r := by
  obtain ⟨H, a, c⟩ := full_cover hq r (le_refl (1 : ℝ))
  exact Nat.sInf_le ⟨H, a, by convert c⟩

/-- **F3.** Covering a fraction `δ` needs at least `δ 2^(q r)` blocks. -/
theorem le_coverNum {q : ℕ → ℕ} (hq : ∀ r, q r ≤ r) (r : ℕ) {δ : ℝ} (h1 : δ ≤ 1) :
    δ * 2 ^ q r ≤ (coverNum (label q) id r δ : ℝ) := by
  have ne : {m | ∃ H : Finset (ℕ × ℕ), H.card = m ∧ δ * 2 ^ r ≤
      (((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => label q (id n) ∈ H).card : ℝ)}.Nonempty := by
    obtain ⟨H, a, c⟩ := full_cover hq r h1
    exact ⟨_, H, a, c⟩
  obtain ⟨H, hc, hH⟩ : ∃ H : Finset (ℕ × ℕ), H.card = coverNum (label q) id r δ ∧ δ * 2 ^ r ≤
      (((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => label q (id n) ∈ H).card : ℝ) := by
    have e : coverNum (label q) id r δ = sInf {m | ∃ H : Finset (ℕ × ℕ), H.card = m ∧
        δ * 2 ^ r ≤ (((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter
          fun n => label q (id n) ∈ H).card : ℝ)} := by
      unfold coverNum; congr 1; ext m; refine exists_congr fun H => ?_; congr!
    rw [e]; exact Nat.sInf_mem ne
  rw [← hc]
  have cnt : ((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => label q (id n) ∈ H).card ≤
      H.card * 2 ^ (r - q r) := by
    simp only [id_eq]
    have m : Set.MapsTo (label q) ((Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => label q n ∈ H)
        H := fun n hn => (Finset.mem_filter.1 hn).2
    rw [Finset.card_eq_sum_card_fiberwise m]
    refine le_trans (Finset.sum_le_sum fun c _ => ?_) (by rw [Finset.sum_const, smul_eq_mul])
    refine le_trans (Finset.card_le_card fun n hn => ?_) (block_card hq r c)
    obtain ⟨hn, e⟩ := Finset.mem_filter.1 hn
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hn).1, e⟩
  have h2 : δ * 2 ^ r ≤ (H.card : ℝ) * 2 ^ (r - q r) := hH.trans (by exact_mod_cast cnt)
  have e : (2 : ℝ) ^ r = 2 ^ q r * 2 ^ (r - q r) := by
    rw [← pow_add, Nat.add_sub_cancel' (hq r)]
  rw [e, ← mul_assoc] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

lemma loglog_le (r : ℕ) : Nat.log 2 (Nat.log 2 r) ≤ r :=
  (Nat.log_le_self _ _).trans (Nat.log_le_self _ _)

/-- **F4.** With `2^⌊log₂ log₂ r⌋` blocks in range `r` the series does not converge. -/
theorem not_summable :
    ¬ Summable fun r => (1 / 2 : ℝ) ^ coverNum (label fun r => Nat.log 2 (Nat.log 2 r)) id r 1 := by
  intro h
  refine Real.not_summable_one_div_natCast (Summable.of_norm_bounded_eventually_nat h ?_)
  filter_upwards [Filter.eventually_ge_atTop 2] with r hr
  have l0 : Nat.log 2 r ≠ 0 := (Nat.log_pos one_lt_two hr).ne'
  have c : coverNum (label fun r => Nat.log 2 (Nat.log 2 r)) id r 1 ≤ Nat.log 2 r :=
    (coverNum_le (q := fun r => Nat.log 2 (Nat.log 2 r)) loglog_le r).trans
      (Nat.pow_log_le_self 2 l0)
  have p : (2 : ℝ) ^ Nat.log 2 r ≤ r := by
    exact_mod_cast Nat.pow_log_le_self 2 (show r ≠ 0 by omega)
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num) (by norm_num) c)
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) p

/-- **F5.** With `2^⌊log₂ r⌋` blocks in range `r` the series converges for every `δ` in `(0, 1]`. -/
theorem summable {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    Summable fun r => (1 / 2 : ℝ) ^ coverNum (label fun r => Nat.log 2 r) id r δ := by
  set t : ℝ := (1 / 2 : ℝ) ^ (δ / 2) with ht
  have t1 : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have t0 : 0 ≤ t := by positivity
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    (summable_geometric_of_lt_one t0 t1)
  have c := le_coverNum (q := fun r => Nat.log 2 r) (fun r => Nat.log_le_self 2 r) r h1
  have p : (r : ℝ) / 2 ≤ 2 ^ Nat.log 2 r := by
    have := Nat.lt_pow_succ_log_self one_lt_two r
    rw [Nat.succ_eq_add_one, pow_succ] at this
    have : (r : ℝ) ≤ 2 ^ Nat.log 2 r * 2 := by exact_mod_cast this.le
    linarith
  have key : δ / 2 * r ≤ (coverNum (label fun r => Nat.log 2 r) id r δ : ℝ) := by
    refine le_trans ?_ c
    have := mul_le_mul_of_nonneg_left p h0.le
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_natCast t, ht, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) key

end R4.H4L.Family

#print axioms R4.H4L.Family.block_card
#print axioms R4.H4L.Family.coverNum_le
#print axioms R4.H4L.Family.le_coverNum
#print axioms R4.H4L.Family.not_summable
#print axioms R4.H4L.Family.summable
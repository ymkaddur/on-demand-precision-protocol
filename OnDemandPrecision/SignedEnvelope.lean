import Mathlib

/-! Lower envelopes of signed finite measures with independently bounded or shared weights. -/

namespace SignedEnvelope

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The smallest signed numerator on a product of real intervals. -/
def lower (a b c : ι → ℝ) : ℝ := ∑ i, min (a i * c i) (b i * c i)

/-- A single attaining endpoint, including the case of zero coefficient. -/
def corner (a b c : ι → ℝ) (i : ι) : ℝ := if 0 ≤ c i then a i else b i

theorem endpoint_le {a b t c : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    min (a * c) (b * c) ≤ t * c := by
  by_cases h : 0 ≤ c
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge h))

omit [Fintype ι] in
theorem corner_mem {a b c : ι → ℝ} (hab : ∀ i, a i ≤ b i) (i : ι) :
    corner a b c i ∈ Set.Icc (a i) (b i) := by
  unfold corner
  split <;> simp [hab i]

theorem corner_attains {a b c : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    ∑ i, corner a b c i * c i = lower a b c := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ c i
  · simp [corner, h, min_eq_left (mul_le_mul_of_nonneg_right (hab i) h)]
  · simp [corner, h, min_eq_right (mul_le_mul_of_nonpos_right (hab i) (le_of_not_ge h))]

theorem lower_le {a b c w : ι → ℝ} (hw : ∀ i, w i ∈ Set.Icc (a i) (b i)) :
    lower a b c ≤ ∑ i, w i * c i := by
  exact Finset.sum_le_sum fun i _ => endpoint_le (hw i).1 (hw i).2

theorem all_above_iff {a b c : ι → ℝ} (hab : ∀ i, a i ≤ b i) (r : ℝ) :
    (∀ w : ι → ℝ, (∀ i, w i ∈ Set.Icc (a i) (b i)) → r < ∑ i, w i * c i) ↔
    r < lower a b c := by
  constructor
  · intro h
    simpa only [corner_attains hab] using h (corner a b c) (corner_mem hab)
  · intro h w hw
    exact h.trans_le (lower_le hw)

theorem normalized_above_iff {w v : ι → ℝ} (mass : 0 < ∑ i, w i) (t : ℝ) :
    t < (∑ i, w i * v i) / (∑ i, w i) ↔ 0 < ∑ i, w i * (v i - t) := by
  rw [lt_div_iff₀ mass]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (∑ i, w i) t, sub_pos]

theorem positive_mass [Nonempty ι] {a b w : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hw : ∀ i, w i ∈ Set.Icc (a i) (b i)) : 0 < ∑ i, w i := by
  apply Finset.sum_pos
  · exact fun i _ => (ha i).trans_le (hw i).1
  · exact Finset.univ_nonempty

/-- An arbitrary normalized read crosses a threshold for all positive admissible weights
exactly when the attainable signed numerator at the lower corner is positive. -/
theorem normalized_box_iff [Nonempty ι] {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) (v : ι → ℝ) (t : ℝ) :
    (∀ w : ι → ℝ, (∀ i, w i ∈ Set.Icc (a i) (b i)) →
      t < (∑ i, w i * v i) / (∑ i, w i)) ↔ 0 < lower a b (fun i => v i - t) := by
  rw [← all_above_iff hab 0]
  exact forall_congr' fun w => forall_congr' fun hw => normalized_above_iff (positive_mass ha hw) t

/-- Tying two weights improves the guarantee from treating them independently. -/
theorem shared_weight_improves (a b x y : ℝ) :
    min (a*x) (b*x) + min (a*y) (b*y) ≤ min (a*(x+y)) (b*(x+y)) := by
  simp only [mul_add]
  exact le_min (add_le_add (min_le_left ..) (min_le_left ..))
    (add_le_add (min_le_right ..) (min_le_right ..))

/-- Zero-width intervals at zero implement masks. One positive lower endpoint suffices. -/
theorem normalized_masked_iff {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (live : ∃ i, 0 < a i) (hab : ∀ i, a i ≤ b i) (v : ι → ℝ) (t : ℝ) :
    (∀ w : ι → ℝ, (∀ i, w i ∈ Set.Icc (a i) (b i)) →
      t < (∑ i, w i * v i) / (∑ i, w i)) ↔ 0 < lower a b (fun i => v i - t) := by
  rw [← all_above_iff hab 0]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  obtain ⟨i, hi⟩ := live
  have hm : 0 < ∑ j, w j := (hi.trans_le (hw i).1).trans_le
    (Finset.single_le_sum (fun j _ => (ha j).trans (hw j).1) (Finset.mem_univ i))
  exact normalized_above_iff hm t

/-- The negative part and the positive part can be charged at different endpoints. -/
theorem endpoint_positive_part {a b : ℝ} (hab : a ≤ b) (d : ℝ) :
    min (a*d) (b*d) = b*d - (b-a)*max d 0 := by
  by_cases hd : 0 ≤ d
  · rw [min_eq_left (mul_le_mul_of_nonneg_right hab hd), max_eq_left hd]
    ring
  · rw [min_eq_right (mul_le_mul_of_nonpos_right hab (le_of_not_ge hd)), max_eq_right (le_of_not_ge hd)]
    ring

/-- The signed positive mass in an interval is bounded using only its two endpoints
and its barycentric coordinate. Summation gives the moment bound for a cell. -/
theorem positive_part_secant (a b t s : ℝ) (hs : 0 ≤ s) (h1 : s ≤ 1) :
    max ((1-s)*a + s*b - t) 0 ≤ (1-s)*max (a-t) 0 + s*max (b-t) 0 := by
  have h0 : 0 ≤ 1-s := sub_nonneg.mpr h1
  apply max_le
  · calc
      (1-s)*a + s*b - t = (1-s)*(a-t) + s*(b-t) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
  · exact add_nonneg (mul_nonneg h0 (le_max_right _ _)) (mul_nonneg hs (le_max_right _ _))

theorem strict_cancellation_example :
    min ((1:ℝ)*1) (3*1) + min (1*(-1)) (3*(-1)) < min (1*(1 + -1)) (3*(1 + -1)) := by
  norm_num

/-- The feedback state may encode the full history, the position, mask and next query. -/
def follow {S : Type*} (step : S → Bool → S) (test : S → Bool) : ℕ → S → S
  | 0, s => s
  | n+1, s => follow step test n (step s (test s))

/-- A one-sided separation at each reachable state suffices for every finite horizon.
The zero side uses the reversed contrast, so ties are included on the false side. -/
theorem follow_of_separation {S : Type*} (step : S → Bool → S) (a b c w : S → ι → ℝ)
    (code : S → Bool) (good : S → Prop) (stable : ∀ s, good s → good (step s (code s)))
    (inside : ∀ s, good s → ∀ i, w s i ∈ Set.Icc (a s i) (b s i))
    (yes : ∀ s, good s → code s = true → 0 < lower (a s) (b s) (c s))
    (no : ∀ s, good s → code s = false → 0 ≤ lower (a s) (b s) (fun i => - c s i))
    (n : ℕ) (s : S) (gs : good s) :
    follow step (fun r => decide (0 < ∑ i, w r i * c r i)) n s = follow step code n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have eqv : decide (0 < ∑ i, w s i * c s i) = code s := by
      cases hs : code s with
      | true =>
        exact decide_eq_true ((yes s gs hs).trans_le (lower_le (inside s gs)))
      | false =>
        have h := (no s gs hs).trans (lower_le (inside s gs))
        simp only [mul_neg, Finset.sum_neg_distrib, neg_nonneg] at h
        exact decide_eq_false (not_lt.mpr h)
    simp only [follow, eqv]
    exact ih _ (stable s gs)

/-- Two marked histories agree with uniform weights. A second positive query separates them. -/
theorem changed_query_witness :
    ((1*0 + 1*1 : ℝ)/(1+1) = (1*1 + 1*0)/(1+1)) ∧
    ((1*0 + 2*1 : ℝ)/(1+2) ≠ (1*1 + 2*0)/(1+2)) := by norm_num

end

end SignedEnvelope

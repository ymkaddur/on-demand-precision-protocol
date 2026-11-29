import Mathlib

/-! Sharp tests for normalized positive sums and bounds for a page with known total weight. -/

namespace WeightedPageBounds

variable {ι : Type*}

noncomputable def corner (lo hi d : ι → ℝ) (i : ι) : ℝ :=
  if 0 ≤ d i then lo i else hi i

theorem corner_admissible (lo hi d : ι → ℝ) (h : ∀ i, lo i ≤ hi i) (i : ι) :
    lo i ≤ corner lo hi d i ∧ corner lo hi d i ≤ hi i := by
  unfold corner
  split <;> simp [h]

theorem corner_lower (lo hi d w : ι → ℝ) (h : ∀ i, lo i ≤ w i ∧ w i ≤ hi i)
    (i : ι) : corner lo hi d i * d i ≤ w i * d i := by
  unfold corner
  split
  next hp => exact mul_le_mul_of_nonneg_right (h i).1 hp
  next hn => exact mul_le_mul_of_nonpos_right (h i).2 (le_of_not_ge hn)

theorem box_nonneg_iff (s : Finset ι) (lo hi d : ι → ℝ) (h : ∀ i, lo i ≤ hi i) (base : ℝ) :
    (∀ w : ι → ℝ, (∀ i, lo i ≤ w i ∧ w i ≤ hi i) →
        0 ≤ base + ∑ i ∈ s, w i * d i) ↔
    0 ≤ base + ∑ i ∈ s, corner lo hi d i * d i := by
  constructor
  · intro hall
    exact hall _ (corner_admissible _ _ _ h)
  · intro hcorner w hw
    have hsum : (∑ i ∈ s, corner lo hi d i * d i) ≤ ∑ i ∈ s, w i * d i :=
      Finset.sum_le_sum (fun i _ => corner_lower lo hi d w hw i)
    linarith

theorem center_sum (s : Finset ι) (w v : ι → ℝ) (t : ℝ) :
    ∑ i ∈ s, w i * (v i - t) = (∑ i ∈ s, w i * v i) - (∑ i ∈ s, w i) * t := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem threshold_iff (s : Finset ι) (w v : ι → ℝ) (n z t : ℝ)
    (hz : 0 < z + ∑ i ∈ s, w i) :
    t ≤ (n + ∑ i ∈ s, w i * v i) / (z + ∑ i ∈ s, w i) ↔
    0 ≤ n - t * z + ∑ i ∈ s, w i * (v i - t) := by
  rw [le_div_iff₀ hz, center_sum]
  constructor <;> intro h <;> linarith only [h, mul_add t z (∑ i ∈ s, w i),
    mul_comm t (∑ i ∈ s, w i)]

theorem robust_threshold_iff (s : Finset ι) (lo hi v : ι → ℝ) (n z t : ℝ)
    (ordered : ∀ i, lo i ≤ hi i)
    (positive : ∀ w : ι → ℝ, (∀ i, lo i ≤ w i ∧ w i ≤ hi i) → 0 < z + ∑ i ∈ s, w i) :
    (∀ w : ι → ℝ, (∀ i, lo i ≤ w i ∧ w i ≤ hi i) →
        t ≤ (n + ∑ i ∈ s, w i * v i) / (z + ∑ i ∈ s, w i)) ↔
    0 ≤ n - t * z + ∑ i ∈ s, corner lo hi (fun j => v j - t) i * (v i - t) := by
  rw [← box_nonneg_iff s lo hi (fun j => v j - t) ordered (n - t * z)]
  constructor
  · intro h w hw
    exact (threshold_iff s w v n z t (positive w hw)).mp (h w hw)
  · intro h w hw
    exact (threshold_iff s w v n z t (positive w hw)).mpr (h w hw)

theorem page_shift (s : Finset ι) (w v : ι → ℝ) (a b : ℝ) :
    (∑ i ∈ s, w i * v i) -
      (a * (∑ i ∈ s, v i) + b * ((∑ i ∈ s, w i) - (s.card : ℝ) * a)) =
    ∑ i ∈ s, (w i - a) * (v i - b) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  ring

theorem page_lower (s : Finset ι) (w v : ι → ℝ) (a b : ℝ)
    (hw : ∀ i ∈ s, a ≤ w i) (hv : ∀ i ∈ s, b ≤ v i) :
    a * (∑ i ∈ s, v i) + b * ((∑ i ∈ s, w i) - (s.card : ℝ) * a) ≤ ∑ i ∈ s, w i * v i := by
  apply sub_nonneg.mp
  rw [page_shift]
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (sub_nonneg.mpr (hw i hi)) (sub_nonneg.mpr (hv i hi)))

theorem page_upper (s : Finset ι) (w v : ι → ℝ) (a b : ℝ)
    (hw : ∀ i ∈ s, a ≤ w i) (hv : ∀ i ∈ s, v i ≤ b) :
    (∑ i ∈ s, w i * v i) ≤ a * (∑ i ∈ s, v i) + b * ((∑ i ∈ s, w i) - (s.card : ℝ) * a) := by
  apply sub_nonpos.mp
  rw [page_shift]
  exact Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hw i hi)) (sub_nonpos.mpr (hv i hi)))

theorem pivot_identity (s : Finset ι) (w v : ι → ℝ) (r m : ℝ) :
    (∑ i ∈ s, w i * v i) - (∑ i ∈ s, w i) * m =
    (∑ i ∈ s, (w i - r) * (v i - m)) + r * ((∑ i ∈ s, v i) - (s.card : ℝ) * m) := by
  rw [← page_shift]
  ring

theorem pivot_bound (s : Finset ι) (w v : ι → ℝ) (r m rad rem : ℝ)
    (hv : ∀ i ∈ s, |v i - m| ≤ rad)
    (hs : |(∑ i ∈ s, v i) - (s.card : ℝ) * m| ≤ rem) :
    |(∑ i ∈ s, w i * v i) - (∑ i ∈ s, w i) * m| ≤
    (∑ i ∈ s, |w i - r|) * rad + |r| * rem := by
  rw [pivot_identity]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

theorem uniform_weights (s : Finset ι) (v : ι → ℝ) (w : ℝ) :
    (∑ i ∈ s, w * v i) = w * ∑ i ∈ s, v i := by
  rw [Finset.mul_sum]

theorem separate_extrema_inconclusive :
    (∀ w : ℝ, 1 ≤ w → w ≤ 2 → (1 : ℝ) ≤ w / w) ∧ (1 : ℝ) / 2 < 1 := by
  constructor
  · intro w h _
    rw [div_self (by linarith : w ≠ 0)]
  · norm_num

theorem marked_read_not_closed :
    (1 : ℝ) / 1 = 2 / 2 ∧ (1 : ℝ) / (1 + 1) ≠ 2 / (2 + 1) := by
  norm_num

end WeightedPageBounds

#print axioms WeightedPageBounds.corner_admissible
#print axioms WeightedPageBounds.corner_lower
#print axioms WeightedPageBounds.box_nonneg_iff
#print axioms WeightedPageBounds.center_sum
#print axioms WeightedPageBounds.threshold_iff
#print axioms WeightedPageBounds.robust_threshold_iff
#print axioms WeightedPageBounds.page_shift
#print axioms WeightedPageBounds.page_lower
#print axioms WeightedPageBounds.page_upper
#print axioms WeightedPageBounds.pivot_identity
#print axioms WeightedPageBounds.pivot_bound
#print axioms WeightedPageBounds.uniform_weights
#print axioms WeightedPageBounds.separate_extrema_inconclusive
#print axioms WeightedPageBounds.marked_read_not_closed

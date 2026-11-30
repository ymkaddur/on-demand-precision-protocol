import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CenteredRead

/-- Centered values make an arbitrary constant weight disappear. -/
theorem shift_weight {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (c : ℝ)
    (h : ∑ i ∈ s, v i = 0) :
    ∑ i ∈ s, (w i - c) * v i = ∑ i ∈ s, w i * v i := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]

/-- The residual of a scalar observer retains only mass deviations and centered values. -/
theorem scalar_residual (n z a m v c : ℝ) (hn : n = m * v + c) :
    n - a * z = m * (v - a) + c + a * (m - z) := by
  rw [hn]
  ring

/-- A residual interval containing zero transfers through a denominator lower bound. -/
theorem normalize_signed (n a z base lo hi : ℝ) (hbase : 0 < base) (hz : base ≤ z)
    (hl : lo ≤ 0) (hu : 0 ≤ hi) (hlo : lo ≤ n - a * z) (hhi : n - a * z ≤ hi) :
    lo / base ≤ n / z - a ∧ n / z - a ≤ hi / base := by
  have hzpos : 0 < z := lt_of_lt_of_le hbase hz
  have hrewrite : n / z - a = (n - a * z) / z := by
    field_simp
  rw [hrewrite]
  constructor
  · apply (le_div_iff₀ hzpos).2
    calc
      lo / base * z ≤ lo / base * base :=
        mul_le_mul_of_nonpos_left hz (div_nonpos_of_nonpos_of_nonneg hl hbase.le)
      _ = lo := div_mul_cancel₀ lo hbase.ne'
      _ ≤ n - a * z := hlo
  · apply (div_le_iff₀ hzpos).2
    calc
      n - a * z ≤ hi := hhi
      _ = hi / base * base := (div_mul_cancel₀ hi hbase.ne').symm
      _ ≤ hi / base * z := mul_le_mul_of_nonneg_left hz (div_nonneg hu hbase.le)

/-- This test of an absolute certificate uses the candidate norm alone. -/
theorem relative_budget (err bound candidate truth tol : ℝ) (ht : 0 ≤ tol) (htruth : 0 < truth)
    (he : err ≤ bound) (htriangle : candidate ≤ truth + err)
    (hcap : bound ≤ tol / (1 + tol) * candidate) : err / truth ≤ tol := by
  apply (div_le_iff₀ htruth).2
  have hpos : 0 < 1 + tol := by linarith
  have hc : err * (1 + tol) ≤ tol * candidate := by
    calc
      err * (1 + tol) ≤ bound * (1 + tol) := mul_le_mul_of_nonneg_right he hpos.le
      _ ≤ tol / (1 + tol) * candidate * (1 + tol) := mul_le_mul_of_nonneg_right hcap hpos.le
      _ = tol * candidate := by field_simp
  have hs := mul_le_mul_of_nonneg_left htriangle ht
  linarith only [hc, hs]

end CenteredRead

#print axioms CenteredRead.shift_weight
#print axioms CenteredRead.scalar_residual
#print axioms CenteredRead.normalize_signed
#print axioms CenteredRead.relative_budget

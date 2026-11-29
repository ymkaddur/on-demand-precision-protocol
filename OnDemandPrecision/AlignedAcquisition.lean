import Mathlib

namespace AlignedAcquisition

/-- A granule is numbered by the quotient of the byte address by its positive width. -/
def footprint (widthMinusOne : ℕ) (requested : Finset ℕ) : Finset ℕ :=
  requested.image fun address => address / (widthMinusOne + 1)

theorem covers_iff_contains_footprint (widthMinusOne : ℕ) (requested fetched : Finset ℕ) :
    footprint widthMinusOne requested ⊆ fetched ↔
      ∀ address ∈ requested, address / (widthMinusOne + 1) ∈ fetched := by
  constructor
  · intro covers address member
    exact covers (Finset.mem_image.mpr ⟨address, member, rfl⟩)
  · intro covers granule member
    obtain ⟨address, present, rfl⟩ := Finset.mem_image.mp member
    exact covers address present

theorem minimum_fetched_bytes (widthMinusOne : ℕ) (requested fetched : Finset ℕ)
    (covers : ∀ address ∈ requested, address / (widthMinusOne + 1) ∈ fetched) :
    (widthMinusOne + 1) * (footprint widthMinusOne requested).card ≤
    (widthMinusOne + 1) * fetched.card := by
  apply Nat.mul_le_mul_left
  exact Finset.card_le_card ((covers_iff_contains_footprint _ _ _).mpr covers)

section Finite

variable {ι : Type*} [Fintype ι]

/-- Joining a consecutive pair of required runs pays for copying its gap.
Splitting it pays for another transaction. A base cost common to all partitions is omitted. -/
noncomputable def optionalCost (gap launch : ι → ℝ) (join : ι → Bool) : ℝ :=
  ∑ i, if join i then gap i else launch i

noncomputable def gapRule (gap launch : ι → ℝ) (i : ι) : Bool :=
  decide (gap i ≤ launch i)

theorem gapRule_cost (gap launch : ι → ℝ) :
    optionalCost gap launch (gapRule gap launch) = ∑ i, min (gap i) (launch i) := by
  unfold optionalCost
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : gap i ≤ launch i
  · simp [gapRule, h]
  · simp [gapRule, h, min_eq_right (le_of_not_ge h)]

theorem gapRule_minimal (gap launch : ι → ℝ) (join : ι → Bool) :
    optionalCost gap launch (gapRule gap launch) ≤ optionalCost gap launch join := by
  rw [gapRule_cost]
  unfold optionalCost
  apply Finset.sum_le_sum
  intro i _
  cases join i <;> simp

end Finite

theorem compact_records_align : (38 * 64 : ℕ) = 16 * 152 := by norm_num

/-- A contiguous run of 38-byte records ends at a 16-byte boundary exactly
when its record count is divisible by eight, provided its start is aligned. -/
theorem compact_alignment_iff (records : ℕ) : 16 ∣ 38 * records ↔ 8 ∣ records := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  omega

/-- Two diagonal preparations passed through an injective transform agree on
an input exactly when their scales agree wherever the input is nonzero. -/
theorem shared_diagonal_iff {ι : Type*} (H : (ι → ℝ) → (ι → ℝ)) (inj : Function.Injective H)
    (p q x : ι → ℝ) :
    H (fun i => p i * x i) = H (fun i => q i * x i) ↔
      ∀ i, x i = 0 ∨ p i = q i := by
  constructor
  · intro eq i
    have point : p i * x i = q i * x i := congrFun (inj eq) i
    have zero : (p i - q i) * x i = 0 := by
      rw [sub_mul, point, sub_self]
    rcases mul_eq_zero.mp zero with h | h
    · exact Or.inr (sub_eq_zero.mp h)
    · exact Or.inl h
  · intro same
    apply congrArg H
    funext i
    rcases same i with h | h
    · simp [h]
    · simp [h]

end AlignedAcquisition

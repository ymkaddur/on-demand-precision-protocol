import Mathlib

namespace RestorationFootprint

open scoped BigOperators

variable {ι γ : Type*} [DecidableEq γ]

/-- Objects demanded by a batch that are absent from the valid base receipt. -/
def exposed (asks : Finset ι) (demand : ι → Finset γ) (base : Finset γ) : Finset γ :=
  asks.biUnion demand \ base

theorem mem_exposed {asks : Finset ι} {demand : ι → Finset γ} {base : Finset γ} {g : γ} :
    g ∈ exposed asks demand base ↔ (∃ i ∈ asks, g ∈ demand i) ∧ g ∉ base := by
  simp [exposed]

theorem exposed_subset_receipt (asks : Finset ι) (demand : ι → Finset γ)
    (base acquired : Finset γ)
    (complete : ∀ i ∈ asks, demand i ⊆ base ∪ acquired) :
    exposed asks demand base ⊆ acquired := by
  intro g hg
  obtain ⟨⟨i, hi, hv⟩, hbase⟩ := mem_exposed.mp hg
  exact (Finset.mem_union.mp (complete i hi hv)).resolve_left hbase

theorem covered_by_exposed (asks : Finset ι) (demand : ι → Finset γ) (base : Finset γ) :
    ∀ i ∈ asks, demand i ⊆ base ∪ exposed asks demand base := by
  intro i hi g hg
  by_cases h : g ∈ base
  · exact Finset.mem_union.mpr (Or.inl h)
  · exact Finset.mem_union.mpr (Or.inr (mem_exposed.mpr ⟨⟨i, hi, hg⟩, h⟩))

theorem larger_base_shrinks (asks : Finset ι) (demand : ι → Finset γ)
    {base₁ base₂ : Finset γ} (h : base₁ ⊆ base₂) :
    exposed asks demand base₂ ⊆ exposed asks demand base₁ := by
  intro g hg
  obtain ⟨required, not_paid⟩ := mem_exposed.mp hg
  exact mem_exposed.mpr ⟨required, fun paid => not_paid (h paid)⟩

/-- A coverage receipt is charged at least for each distinct marginal object. -/
theorem minimum_price (asks : Finset ι) (demand : ι → Finset γ)
    (base acquired : Finset γ) (price : γ → ℕ)
    (complete : ∀ i ∈ asks, demand i ⊆ base ∪ acquired) :
    ∑ g ∈ exposed asks demand base, price g ≤ ∑ g ∈ acquired, price g := by
  exact Finset.sum_le_sum_of_subset (exposed_subset_receipt asks demand base acquired complete)

/-- When every marginal object costs at least `unit`, the count of distinct
objects must fit in the budget remaining after the base charge. -/
theorem count_budget (asks : Finset ι) (demand : ι → Finset γ)
    (base acquired : Finset γ) (price : γ → ℕ) (unit baseCost accepted perItem : ℕ)
    (complete : ∀ i ∈ asks, demand i ⊆ base ∪ acquired)
    (perObject : ∀ g ∈ exposed asks demand base, unit ≤ price g)
    (budget : baseCost + (∑ g ∈ acquired, price g) ≤ accepted * perItem) :
    (exposed asks demand base).card * unit ≤ accepted * perItem - baseCost := by
  have count : (exposed asks demand base).card * unit ≤ ∑ g ∈ exposed asks demand base, price g := by
    simpa using (Finset.sum_le_sum perObject :
      ∑ _g ∈ exposed asks demand base, unit ≤ ∑ g ∈ exposed asks demand base, price g)
  have total := count.trans (minimum_price asks demand base acquired price complete)
  omega

theorem multidimensional_price {κ : Type*} (asks : Finset ι) (demand : ι → Finset γ)
    (base acquired : Finset γ) (charges : γ → κ → ℕ)
    (complete : ∀ i ∈ asks, demand i ⊆ base ∪ acquired) :
    ∀ resource, ∑ g ∈ exposed asks demand base, charges g resource ≤
      ∑ g ∈ acquired, charges g resource := by
  intro resource
  exact minimum_price asks demand base acquired (fun g => charges g resource) complete

theorem reusing_one_object (g : γ) :
    exposed (Finset.univ : Finset (Fin 2)) (fun _ => {g}) ∅ = {g} := by
  ext x
  rw [mem_exposed]
  simp

variable [DecidableEq ι]

/-- Cost of a cut in the closure network for optional, already revealed work.
`startup` is paid once when at least one request is accepted. -/
def residualCut (offered selected : Finset ι) (demand : ι → Finset γ)
    (base acquired : Finset γ) (credit : ι → ℕ) (price : γ → ℕ) (startup : ℕ) : ℕ :=
  (∑ i ∈ offered \ selected, credit i) + (∑ g ∈ acquired, price g) +
    (if selected = ∅ then 0 else startup) +
    (if exposed selected demand base ⊆ acquired then 0 else 1 + ∑ i ∈ offered, credit i)

/-- A cut that crosses an acquisition dependency is worse than rejecting everything. -/
theorem invalid_cut_strictly_above_reject_all (offered selected : Finset ι)
    (demand : ι → Finset γ) (base acquired : Finset γ)
    (credit : ι → ℕ) (price : γ → ℕ) (startup : ℕ)
    (h : ¬ exposed selected demand base ⊆ acquired) :
    (∑ i ∈ offered, credit i) < residualCut offered selected demand base acquired credit price startup := by
  simp only [residualCut, if_neg h]
  omega

/-- With the accepted requests fixed, purchasing precisely the marginal objects
is a minimum cut among all complete purchase receipts. -/
theorem minimal_cut_for_fixed_selection (offered selected : Finset ι)
    (demand : ι → Finset γ) (base acquired : Finset γ)
    (credit : ι → ℕ) (price : γ → ℕ) (startup : ℕ)
    (h : exposed selected demand base ⊆ acquired) :
    residualCut offered selected demand base (exposed selected demand base) credit price startup ≤
      residualCut offered selected demand base acquired credit price startup := by
  have cost : (∑ g ∈ exposed selected demand base, price g) ≤ ∑ g ∈ acquired, price g :=
    Finset.sum_le_sum_of_subset h
  have self : exposed selected demand base ⊆ exposed selected demand base := fun _ hg => hg
  simp only [residualCut, if_pos self, if_pos h, Nat.add_zero]
  omega

omit [DecidableEq ι] in
/-- Independent statement of a cut's completeness, using only the explicit demand lists. -/
theorem complete_cut_statement_pin (selected : Finset ι) (demand : ι → Finset γ)
    (base acquired : Finset γ) : exposed selected demand base ⊆ acquired ↔
      ∀ i ∈ selected, ∀ g ∈ demand i, g ∈ base ∨ g ∈ acquired := by
  constructor
  · intro h i hi g hg
    by_cases inBase : g ∈ base
    · exact Or.inl inBase
    · exact Or.inr (h (mem_exposed.mpr ⟨⟨i, hi, hg⟩, inBase⟩))
  · intro h
    exact exposed_subset_receipt selected demand base acquired
      (fun i hi _ hg => Finset.mem_union.mpr (h i hi _ hg))

end RestorationFootprint

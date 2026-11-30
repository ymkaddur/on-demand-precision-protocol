import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Finite certificates, factored actions, and the mass needed for normalized updates. -/

namespace ObservableAcquisition

/-- A set of observed coordinates determines the result at the given input. -/
def Determines {Ω ι A R : Type*} (observe : Ω → ι → A) (value : Ω → R)
    (target : Ω) (read : Set ι) : Prop :=
  ∀ other, (∀ i ∈ read, observe target i = observe other i) → value target = value other

theorem determines_iff_hits {Ω ι A R : Type*} (observe : Ω → ι → A) (value : Ω → R)
    (target : Ω) (read : Set ι) :
    Determines observe value target read ↔
      ∀ other, value target ≠ value other →
        ∃ i ∈ read, observe target i ≠ observe other i := by
  classical
  constructor
  · intro determines other different
    by_contra no_witness
    apply different
    apply determines
    intro i hi
    by_contra ne
    exact no_witness ⟨i, hi, ne⟩
  · intro hits other same
    by_contra ne
    obtain ⟨i, hi, different⟩ := hits other ne
    exact different (same i hi)

theorem determines_pair {Ω ι A R S : Type*} (observe : Ω → ι → A)
    (value : Ω → R) (extra : Ω → S) (target : Ω) (read : Set ι) :
    Determines observe (fun t ↦ (value t, extra t)) target read ↔
      Determines observe value target read ∧ Determines observe extra target read := by
  constructor
  · intro h
    exact ⟨fun other same ↦ congrArg Prod.fst (h other same),
      fun other same ↦ congrArg Prod.snd (h other same)⟩
  · rintro ⟨h1, h2⟩ other same
    exact Prod.ext (h1 other same) (h2 other same)

theorem projective_action {ι : Type*} (region : Finset ι) (p x : ι → ℤ) (a : ℤ) :
    (∑ i ∈ region, (a * p i) * x i) = a * (∑ i ∈ region, p i * x i) := by
  simp only [mul_assoc, Finset.mul_sum]

theorem normalized_read_iff_cross {n₁ n₂ d₁ d₂ : ℝ} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    n₁ / d₁ = n₂ / d₂ ↔ n₁ * d₂ = n₂ * d₁ :=
  div_eq_div_iff h₁ h₂

/-- An equal read can hide different masses, which a common marked insert exposes. -/
theorem insertion_separates {d₁ d₂ old new weight : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hmass : d₂ ≠ d₁) (hmark : new ≠ old) (hw : 0 < weight) :
    (old * d₁ + weight * new) / (d₁ + weight) ≠
    (old * d₂ + weight * new) / (d₂ + weight) := by
  intro same
  have crossed := (div_eq_div_iff (ne_of_gt (add_pos h₁ hw)) (ne_of_gt (add_pos h₂ hw))).mp same
  have separated : weight * (new - old) * (d₂ - d₁) =
      (old * d₁ + weight * new) * (d₂ + weight) -
      (old * d₂ + weight * new) * (d₁ + weight) := by ring
  rw [crossed, sub_self] at separated
  exact mul_ne_zero (mul_ne_zero (ne_of_gt hw) (sub_ne_zero.mpr hmark))
    (sub_ne_zero.mpr hmass) separated

end ObservableAcquisition

#print axioms ObservableAcquisition.determines_iff_hits
#print axioms ObservableAcquisition.determines_pair
#print axioms ObservableAcquisition.projective_action
#print axioms ObservableAcquisition.normalized_read_iff_cross
#print axioms ObservableAcquisition.insertion_separates

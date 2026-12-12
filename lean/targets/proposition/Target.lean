import Mathlib

open Matrix
open scoped BigOperators

/-- The matrix of the rank-one projector for a unit ket. -/
noncomputable def fisherDesignProjector {d : ℕ} (x : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec x (star x)

/-- The tensor power in the basis of words of length s. -/
noncomputable def fisherDesignTensorPower {d : ℕ} (s : ℕ) (P : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin s → Fin d) (Fin s → Fin d) ℂ :=
  Matrix.of fun u v => ∏ j : Fin s, P (u j) (v j)

/-- Averaging all tensor-factor permutations projects onto symmetric tensors. -/
noncomputable def fisherDesignSymmetricProjector (d s : ℕ) :
    Matrix (Fin s → Fin d) (Fin s → Fin d) ℂ := by
  classical
  exact Matrix.of fun u v =>
    (∑ σ : Equiv.Perm (Fin s), if v ∘ σ = u then (1 : ℂ) else 0) / (s.factorial : ℂ)

/-- The finite, positively weighted exact complex projective designs of Equation 2. -/
def FisherExactProjectiveDesign (d t : ℕ) {m : ℕ} (w : Fin m → ℝ)
    (φ : Fin m → Fin d → ℂ) : Prop :=
  (∀ i, 0 < w i) ∧
  (∑ i, w i) = 1 ∧
  (∀ i, star (φ i) ⬝ᵥ φ i = 1) ∧
  (∀ s : ℕ, 1 ≤ s → s ≤ t →
    (∑ i, (w i : ℂ) • fisherDesignTensorPower s (fisherDesignProjector (φ i))) =
      ((Nat.choose (d + s - 1) s : ℂ)⁻¹) • fisherDesignSymmetricProjector d s)

/-- Equation 10 for the associated measurement, with zero Born terms omitted. -/
noncomputable def fisherDesignNormalizedForm {d m : ℕ} (w : Fin m → ℝ)
    (φ : Fin m → Fin d → ℂ) (ψ ν : Fin d → ℂ) : ℝ := by
  classical
  exact ∑ i : Fin m,
    let a := star (φ i) ⬝ᵥ ψ
    let b := star (φ i) ⬝ᵥ ν
    if 0 < Complex.normSq a then
      ((d : ℝ) * w i) * (Complex.re (star a * b)) ^ 2 / Complex.normSq a
    else 0

/-- Directional values over all admissible designs, pure kets, and unit horizontal kets. -/
def fisherDesignDirectionalValues (d t : ℕ) : Set ℝ :=
  {r | ∃ (m : ℕ) (w : Fin m → ℝ) (φ : Fin m → Fin d → ℂ) (ψ ν : Fin d → ℂ),
    FisherExactProjectiveDesign d t w φ ∧
    star ψ ⬝ᵥ ψ = 1 ∧
    star ν ⬝ᵥ ν = 1 ∧
    star ψ ⬝ᵥ ν = 0 ∧
    r = fisherDesignNormalizedForm w φ ψ ν}

/-- Certifies the value of Equation 16 as a uniform bound with sharpness at every tolerance. -/
def FisherEvenOrderGuarantee (value : ℕ → ℕ → ℝ) : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → 2 ≤ k →
    (∀ r ∈ fisherDesignDirectionalValues d (2 * k), value d k ≤ r) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ r ∈ fisherDesignDirectionalValues d (2 * k), r < value d k + ε)

/-- A solution provides a concrete value function and certifies its optimality. -/
def wishpool_target_prop : Prop :=
  ∃ value : ℕ → ℕ → ℝ, FisherEvenOrderGuarantee value

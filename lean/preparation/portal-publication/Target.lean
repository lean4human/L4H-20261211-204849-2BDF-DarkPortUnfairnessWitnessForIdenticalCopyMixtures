import Mathlib

def wishpool_target_prop : Prop :=
  let amplitude (u v : ℕ → ℂ) (light dark : ℕ) : ℂ :=
    let normalization :=
      Real.sqrt ((2 : ℝ) ^ (light + dark) *
        (Nat.factorial light : ℝ) * (Nat.factorial dark : ℝ))
    (Finset.sum (Finset.range (light + 1)) (fun r =>
      Finset.sum (Finset.range (dark + 1)) (fun s =>
        let firstMode := r + s
        let secondMode := light + dark - firstMode
        let coefficient : ℝ :=
          (-1 : ℝ) ^ (dark - s) * (Nat.choose light r : ℝ) *
            (Nat.choose dark s : ℝ) *
            Real.sqrt ((Nat.factorial firstMode : ℝ) * (Nat.factorial secondMode : ℝ))
        Complex.ofReal coefficient * u firstMode * v secondMode))) / Complex.ofReal normalization
  ∀ (mixtureWeights : ℕ → ℝ) (stateWeights : ℕ → ℕ → ℝ)
      (stateVectors : ℕ → ℕ → ℕ → ℂ),
    (∀ i, 0 ≤ mixtureWeights i) → HasSum mixtureWeights (1 : ℝ) →
    (∀ i a, 0 ≤ stateWeights i a) → (∀ i, HasSum (stateWeights i) (1 : ℝ)) →
    (∀ i a, HasSum (fun k : ℕ => ‖stateVectors i a k‖ ^ 2) (1 : ℝ)) →
    let probability (dark : ℕ) : ℝ :=
      tsum (fun light : ℕ =>
        tsum (fun i : ℕ => mixtureWeights i *
          tsum (fun a : ℕ => stateWeights i a *
            tsum (fun b : ℕ => stateWeights i b *
              ‖amplitude (stateVectors i a) (stateVectors i b) light dark‖ ^ 2))))
    ∀ (parameter : ℝ), parameter ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (zerothSum firstSum secondSum : ℝ),
        HasSum (fun n : ℕ => probability n * parameter ^ n) zerothSum →
        HasSum (fun n : ℕ => probability (n + 1) * ((n : ℝ) + 1) * parameter ^ n) firstSum →
        HasSum (fun n : ℕ => probability (n + 2) * ((n : ℝ) + 2) *
          ((n : ℝ) + 1) * parameter ^ n) secondSum →
        firstSum ^ 2 ≤ zerothSum * secondSum

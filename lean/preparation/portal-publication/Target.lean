import Mathlib

def wishpool_target_prop : Prop :=
  let besselI (order u : ℝ) : ℝ :=
    tsum (fun n : ℕ =>
      Real.rpow (u / 2) (2 * (n : ℝ) + order) /
        ((Nat.factorial n : ℝ) * Real.Gamma ((n : ℝ) + order + 1)))
  let logWeightedBesselI (order u : ℝ) : ℝ :=
    Real.log (Real.sqrt u * besselI order u)
  ∀ (order x y weight : ℝ),
    0 ≤ order → 0 < x → 0 < y → x ≠ y → 0 < weight → weight < 1 →
      weight * logWeightedBesselI order x + (1 - weight) * logWeightedBesselI order y <
        logWeightedBesselI order (weight * x + (1 - weight) * y)

import Mathlib
import DunkleyExt

/-! # Interpolation remainder for DARA

Candidate formalization for Lean 4.19.0. The hypotheses explicitly give
first and second derivatives on the interior of the interval.
The error estimate itself is NOT a hypothesis.
-/
namespace Dunkley

open Set

private theorem quadratic_derivative (M x : ℝ) :
    HasDerivAt (fun z : ℝ => M / 2 * z ^ 2) (M * x) x := by
  have h : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id' x
  convert HasDerivAt.const_mul (M / 2) (h.mul h) using 1 <;>
    simp [pow_two] <;> ring

private theorem linear_derivative (M x : ℝ) :
    HasDerivAt (fun z : ℝ => M * z) M x := by
  simpa only [mul_one] using
    HasDerivAt.const_mul M (hasDerivAt_id' x)

/-- A lower bound on the second derivative gives a convex quadratic correction. -/
theorem convex_corrected (f f₁ f₂ : ℝ → ℝ) (a b M : ℝ)
    (hc : ContinuousOn f (Icc a b))
    (h₁ : ∀ x ∈ interior (Icc a b), HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ interior (Icc a b), HasDerivAt f₁ (f₂ x) x)
    (hlower : ∀ x ∈ interior (Icc a b), -M ≤ f₂ x) :
    ConvexOn ℝ (Icc a b) (fun z => f z + M / 2 * z ^ 2) := by
  have hq : Continuous (fun z : ℝ => M / 2 * z ^ 2) := by fun_prop
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
    (f' := fun z => f₁ z + M * z)
    (f'' := fun z => f₂ z + M)
    (hc.add hq.continuousOn) ?_ ?_ ?_
  · intro x hx
    exact ((h₁ x hx).add (quadratic_derivative M x)).hasDerivWithinAt
  · intro x hx
    exact ((h₂ x hx).add (linear_derivative M x)).hasDerivWithinAt
  · intro x hx
    have h := hlower x hx
    dsimp
    linarith

/-- One-sided pointwise interpolation estimate, derived from convexity. -/
theorem interpolation_upper (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a ≤ b) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hc : ContinuousOn f (Icc a b))
    (h₁ : ∀ x ∈ interior (Icc a b), HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ interior (Icc a b), HasDerivAt f₁ (f₂ x) x)
    (hlower : ∀ x ∈ interior (Icc a b), -M ≤ f₂ x) :
    f ((1 - t) * a + t * b) - ((1 - t) * f a + t * f b)
      ≤ M / 2 * t * (1 - t) * (b - a)^2 := by
  have hconv := convex_corrected f f₁ f₂ a b M hc h₁ h₂ hlower
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have h := hconv.2 ha hb (a := 1 - t) (b := t)
    (sub_nonneg.mpr ht₁) ht₀ (by ring)
  simp only [smul_eq_mul] at h
  nlinarith only [h]

/-- Two-sided local remainder bound, before taking the worst case over t. -/
theorem interpolation_pointwise (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a ≤ b) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hc : ContinuousOn f (Icc a b))
    (h₁ : ∀ x ∈ interior (Icc a b), HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ interior (Icc a b), HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ interior (Icc a b), |f₂ x| ≤ M) :
    |f ((1 - t) * a + t * b) - ((1 - t) * f a + t * f b)|
      ≤ M / 2 * t * (1 - t) * (b - a)^2 := by
  have hu := interpolation_upper f f₁ f₂ a b M t hab ht₀ ht₁ hc h₁ h₂
    (fun x hx => (abs_le.mp (hbound x hx)).1)
  have hl := interpolation_upper (fun z => -f z) (fun z => -f₁ z)
    (fun z => -f₂ z) a b M t hab ht₀ ht₁ hc.neg
    (fun x hx => (h₁ x hx).neg) (fun x hx => (h₂ x hx).neg)
    (by
      intro x hx
      have h := (abs_le.mp (hbound x hx)).2
      dsimp
      linarith)
  apply abs_le.mpr
  constructor
  · linarith only [hl]
  · exact hu

/-- Sharp uniform one-dimensional error bound. Every t in [0,1] is covered.
    Unlike accept_cell, the interpolation inequality is derived from calculus. -/
theorem interpolation_uniform (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hc : ContinuousOn f (Icc a b))
    (h₁ : ∀ x ∈ interior (Icc a b), HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ interior (Icc a b), HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ interior (Icc a b), |f₂ x| ≤ M) :
    |f ((1 - t) * a + t * b) - ((1 - t) * f a + t * f b)|
      ≤ M * (b - a)^2 / 8 := by
  have hp := interpolation_pointwise f f₁ f₂ a b M t hab ht₀ ht₁ hc h₁ h₂ hbound
  have ht : t * (1 - t) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hfac : 0 ≤ M * (b - a)^2 / 2 := by positivity
  calc
    _ ≤ M / 2 * t * (1 - t) * (b - a)^2 := hp
    _ = (M * (b - a)^2 / 2) * (t * (1 - t)) := by ring
    _ ≤ (M * (b - a)^2 / 2) * (1 / 4) :=
      mul_le_mul_of_nonneg_left ht hfac
    _ = M * (b - a)^2 / 8 := by ring

/-- End-to-end adaptive cell certificate: if the squared width test passes,
    the error is bounded at every position in the cell. -/
theorem interpolation_accept (f f₁ f₂ : ℝ → ℝ) (a b M t eps : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hc : ContinuousOn f (Icc a b))
    (h₁ : ∀ x ∈ interior (Icc a b), HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ interior (Icc a b), HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ interior (Icc a b), |f₂ x| ≤ M)
    (hstep : M * (b - a)^2 ≤ 8 * eps) :
    |f ((1 - t) * a + t * b) - ((1 - t) * f a + t * f b)| ≤ eps := by
  have h := interpolation_uniform f f₁ f₂ a b M t hab hM ht₀ ht₁ hc h₁ h₂ hbound
  linarith

/-- Sharpness example: f(x)=M*x²/2 on [0,1], evaluated at the midpoint.
    Its second derivative is M. The upper bound cannot be improved uniformly. -/
theorem interpolation_sharp_unit (M : ℝ) (hM : 0 ≤ M) :
    |M / 2 * (1 / 2 : ℝ)^2 - ((1 / 2 : ℝ) * (M / 2))| = M / 8 := by
  rw [show M / 2 * (1 / 2 : ℝ)^2 - ((1 / 2 : ℝ) * (M / 2)) = -(M / 8) by ring,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ M / 8)]

/-- Necessary indistinguishability condition in an actual metric space. -/
theorem common_observation_metric {X : Type*} [MetricSpace X]
    (x y z : X) (eps : ℝ) (hx : dist x z ≤ eps) (hy : dist y z ≤ eps) :
    dist x y ≤ 2 * eps := by
  have h := dist_triangle x z y
  rw [dist_comm z y] at h
  linarith

#print axioms convex_corrected
#print axioms interpolation_upper
#print axioms interpolation_pointwise
#print axioms interpolation_uniform
#print axioms interpolation_accept
#print axioms interpolation_sharp_unit
#print axioms common_observation_metric

end Dunkley

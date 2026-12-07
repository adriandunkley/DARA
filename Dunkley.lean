import Mathlib

/-! # Dunkley Smooth-Relief: algebraic certificate layer
    Draft, NOT compiler-validated. No `sorry` or custom axioms.
    Analytic hypotheses (inner-product identity; C² interpolation bound) are
    supplied explicitly. These lemmas do not formalise the full calculus proof.
-/
namespace Dunkley

/-- If vectors have lengths at least one, their squared normalised distance
    is bounded by their original squared distance, given the exact identity
    `rawSq = (a-b)^2 + a*b*unitSq`. -/
theorem normalized_distance_sq_le
    (a b rawSq unitSq : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : 0 ≤ unitSq)
    (hid : rawSq = (a - b)^2 + a * b * unitSq) :
    unitSq ≤ rawSq := by
  have hbn : 0 ≤ b := by linarith
  have hab : 1 ≤ a*b := by
    calc
      1 ≤ b := hb
      _ = 1*b := by ring
      _ ≤ a*b := mul_le_mul_of_nonneg_right ha hbn
  have hmul : unitSq ≤ a*b*unitSq := by
    calc
      unitSq = 1*unitSq := by ring
      _ ≤ a*b*unitSq := mul_le_mul_of_nonneg_right hab hu
  rw [hid]
  nlinarith [sq_nonneg (a-b)]

/-- ReLU/positive-part clipping is nonexpansive for the absolute metric. -/
theorem positive_part_nonexpansive (x y : ℝ) :
    |max 0 x - max 0 y| ≤ |x-y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_left hx, max_eq_right hy]
    rw [abs_of_nonpos (by linarith : 0-y ≤ 0),
      abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  · rw [max_eq_right hx, max_eq_left hy]
    rw [abs_of_nonneg (by linarith : 0 ≤ x-0),
      abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  · rw [max_eq_right hx, max_eq_right hy]

/-- An observation bound follows from the normal-to-light projection bound.
    hdot is the Cauchy–Schwarz consequence for unit illumination. -/
theorem clipped_shading_bound (x y rho delta : ℝ)
    (hrho : 0 ≤ rho) (hdot : |x-y| ≤ delta) :
    rho * |max 0 x - max 0 y| ≤ rho * delta := by
  exact mul_le_mul_of_nonneg_left
    (le_trans (positive_part_nonexpansive x y) hdot) hrho

/-- Certificate implied by a squared step-size bound. M is a local curvature
    upper bound; the interpolation estimate itself is an explicit hypothesis. -/
theorem accept_cell (err M h eps : ℝ)
    (herr : err ≤ M*h^2/8) (hstep : M*h^2 ≤ 8*eps) : err ≤ eps := by
  linarith

/-- If two observation vectors lie in the same radius-eps ball, their
    distance is at most twice eps. Here d values are abstract distances. -/
theorem common_observation_necessary (d da db eps : ℝ)
    (htriangle : d ≤ da + db) (ha : da ≤ eps) (hb : db ≤ eps) :
    d ≤ 2*eps := by linarith

/-- Scalar propagation of cellwise point-replacement error into a weighted loss.
    General finite-sum version is proved in the manuscript, not here. -/
theorem weighted_two_cell_bound (w1 w2 e1 e2 b1 b2 : ℝ)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (he1 : |e1| ≤ b1) (he2 : |e2| ≤ b2) :
    |w1*e1 + w2*e2| ≤ w1*b1 + w2*b2 := by
  calc
    |w1*e1 + w2*e2| ≤ |w1*e1| + |w2*e2| := abs_add_le _ _
    _ = w1*|e1| + w2*|e2| := by rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
    _ ≤ w1*b1 + w2*b2 := add_le_add (mul_le_mul_of_nonneg_left he1 hw1) (mul_le_mul_of_nonneg_left he2 hw2)

#print axioms normalized_distance_sq_le
#print axioms positive_part_nonexpansive
#print axioms clipped_shading_bound
#print axioms accept_cell
#print axioms common_observation_necessary
#print axioms weighted_two_cell_bound
end Dunkley

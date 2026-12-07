import Mathlib
import Dunkley

/-! # Dunkley Smooth-Relief: extension of the certificate layer

`Dunkley.lean` proves six algebraic lemmas in which the geometric facts enter as hypotheses on real numbers.
This file discharges those hypotheses for actual vectors, so that the normal-map and shading steps of
Proposition 1 of the manuscript are proved from the definitions:

* `norm_sub_sq_eq_radial_add_angular` : the identity `‖u - v‖² = (‖u‖ - ‖v‖)² + ‖u‖ ‖v‖ ‖u/‖u‖ - v/‖v‖‖²`;
* `normalize_nonexpansive` : normalizing vectors of length at least one does not increase their distance;
* `shading_le` : Lambertian intensity with clipping is `rho`-Lipschitz in the unit normal;
* `graph_normal_dist_le`, `graph_shading_le` : the same for the graph normal `(-p, 1)/√(1 + ‖p‖²)`, which is
  Proposition 1 pointwise: `|I(p) - I(q)| ≤ rho ‖p - q‖`;
* `weighted_finset_bound` : the finite-sum form of the weighted loss bound;
* `interp_product_le`, `accept_cell_2d` : the sharp-constant step and the two-dimensional cell certificate.

Not formalized here: the C² interpolation remainder itself (the convexity argument of Section 3), the
supremum over a region, the observation-ambiguity statement for general operators, and the coreset bound.
-/

namespace Dunkley

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact identity behind Proposition 1: squared distance splits into a radial and an angular part. -/
theorem norm_sub_sq_eq_radial_add_angular (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖u - v‖ ^ 2 = (‖u‖ - ‖v‖) ^ 2 + ‖u‖ * ‖v‖ * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 := by
  have ha : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hb : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, norm_inv, norm_inv, norm_norm, norm_norm]
  field_simp
  ring

/-- Normalising two vectors of length at least one does not increase the distance between them. -/
theorem normalize_nonexpansive (u v : E) (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ ‖u - v‖ := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    linarith
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    linarith
  have hsq : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 ≤ ‖u - v‖ ^ 2 :=
    normalized_distance_sq_le ‖u‖ ‖v‖ (‖u - v‖ ^ 2) (‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2) hu hv
      (sq_nonneg _) (norm_sub_sq_eq_radial_add_angular u v hu0 hv0)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- Clipped Lambertian intensity `rho * max 0 (inner n l)` is `rho`-Lipschitz in the normal `n`
for a unit light direction `l`. -/
theorem shading_le (x y l : E) (rho : ℝ) (hrho : 0 ≤ rho) (hl : ‖l‖ = 1) :
    rho * |max 0 (@inner ℝ E _ x l) - max 0 (@inner ℝ E _ y l)| ≤ rho * ‖x - y‖ := by
  apply clipped_shading_bound _ _ _ _ hrho
  rw [← inner_sub_left]
  calc |@inner ℝ E _ (x - y) l| ≤ ‖x - y‖ * ‖l‖ := abs_real_inner_le_norm _ _
    _ = ‖x - y‖ := by rw [hl, mul_one]

end InnerProduct

section Graph

variable {F : Type*} [NormedAddCommGroup F]

/-- The vector `(-p, 1)` normal to a graph of slope `p`, before normalization. -/
noncomputable def lift (p : F) : WithLp 2 (F × ℝ) := (WithLp.equiv 2 (F × ℝ)).symm (-p, 1)

theorem norm_lift_sq (p : F) : ‖lift p‖ ^ 2 = ‖p‖ ^ 2 + 1 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [lift]

theorem one_le_norm_lift (p : F) : 1 ≤ ‖lift p‖ := by
  have h := norm_lift_sq p
  have h0 := norm_nonneg (lift p)
  nlinarith [sq_nonneg ‖p‖]

theorem norm_lift_sub (p q : F) : ‖lift p - lift q‖ = ‖p - q‖ := by
  have h : ‖lift p - lift q‖ ^ 2 = ‖p - q‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [lift]
    rw [show -p + q = -(p - q) by abel, norm_neg]
  have h1 := norm_nonneg (lift p - lift q)
  have h2 := norm_nonneg (p - q)
  nlinarith [h, h1, h2]

variable [InnerProductSpace ℝ F]

/-- The unit graph normal `(-p, 1)/√(1 + ‖p‖²)`. -/
noncomputable def graphNormal (p : F) : WithLp 2 (F × ℝ) := ‖lift p‖⁻¹ • lift p

/-- Proposition 1, first claim: the graph normal is 1-Lipschitz in the slope. -/
theorem graph_normal_dist_le (p q : F) : ‖graphNormal p - graphNormal q‖ ≤ ‖p - q‖ := by
  have h := normalize_nonexpansive (lift p) (lift q) (one_le_norm_lift p) (one_le_norm_lift q)
  rw [norm_lift_sub] at h
  exact h

/-- Proposition 1, second claim, pointwise: clipped Lambertian intensity changes by at most
`rho * ‖p - q‖` when the slope changes from `q` to `p`, for a unit light direction. -/
theorem graph_shading_le (p q : F) (l : WithLp 2 (F × ℝ)) (rho : ℝ) (hrho : 0 ≤ rho) (hl : ‖l‖ = 1) :
    rho * |max 0 (@inner ℝ (WithLp 2 (F × ℝ)) _ (graphNormal p) l)
        - max 0 (@inner ℝ (WithLp 2 (F × ℝ)) _ (graphNormal q) l)| ≤ rho * ‖p - q‖ :=
  le_trans (shading_le _ _ l rho hrho hl)
    (mul_le_mul_of_nonneg_left (graph_normal_dist_le p q) hrho)

end Graph

/-- Finite-sum form of the weighted loss bound (the two-cell lemma for any finite index set). -/
theorem weighted_finset_bound {ι : Type*} (s : Finset ι) (w e b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ s, |e i| ≤ b i) :
    |∑ i ∈ s, w i * e i| ≤ ∑ i ∈ s, w i * b i := by
  calc |∑ i ∈ s, w i * e i| ≤ ∑ i ∈ s, |w i * e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i * b i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)

/-- The step from `M (x - a)(b - x)/2` to the sharp constant `M (b - a)²/8`. -/
theorem interp_product_le (a b x : ℝ) : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
  nlinarith [sq_nonneg (2 * x - a - b)]

/-- Two-dimensional cell certificate of the Phase 2 report: the bilinear interpolation error is at
most the sum of the two one-dimensional bounds, so a joint step-size condition accepts the cell. -/
theorem accept_cell_2d (err ex et Mx Mt hx ht eps : ℝ)
    (hsplit : err ≤ ex + et) (hxb : ex ≤ Mx * hx ^ 2 / 8) (htb : et ≤ Mt * ht ^ 2 / 8)
    (hstep : Mx * hx ^ 2 + Mt * ht ^ 2 ≤ 8 * eps) : err ≤ eps := by
  linarith

#print axioms norm_sub_sq_eq_radial_add_angular
#print axioms normalize_nonexpansive
#print axioms shading_le
#print axioms norm_lift_sq
#print axioms one_le_norm_lift
#print axioms norm_lift_sub
#print axioms graph_normal_dist_le
#print axioms graph_shading_le
#print axioms weighted_finset_bound
#print axioms interp_product_le
#print axioms accept_cell_2d

end Dunkley

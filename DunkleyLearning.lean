import Mathlib
import DunkleyInterpolation

/-! # DARA: tensor-product interpolation and learning certificates

These are deterministic statements. They do not assume that a sparse
pilot sample can discover a valid derivative or Lipschitz bound.
The learning certificate is for weighted empirical loss, not test risk.
-/
namespace Dunkley

open Set
open scoped BigOperators

/-- Linear interpolation of two real values. -/
def blend (s u v : ℝ) : ℝ := (1 - s) * u + s * v

/-- Convex combinations of endpoints stay in the interval. -/
theorem blend_mem (a b s : ℝ) (hab : a ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    blend s a b ∈ Icc a b := by
  constructor
  · have h := mul_nonneg hs0 (sub_nonneg.mpr hab)
    unfold blend
    nlinarith only [h]
  · have h := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hab)
    unfold blend
    nlinarith only [h]

/-- A convex combination cannot magnify two errors bounded by E. -/
theorem blend_error (s u v u' v' E : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : |u - u'| ≤ E) (hv : |v - v'| ≤ E) :
    |blend s u v - blend s u' v'| ≤ E := by
  have hs : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hsum : blend s u v - blend s u' v' =
      (1 - s) * (u - u') + s * (v - v') := by
    unfold blend
    ring
  rw [hsum]
  calc
    _ ≤ |(1 - s) * (u - u')| + |s * (v - v')| := abs_add_le _ _
    _ = (1 - s) * |u - u'| + s * |v - v'| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hs0]
    _ ≤ (1 - s) * E + s * E :=
      add_le_add (mul_le_mul_of_nonneg_left hu hs)
        (mul_le_mul_of_nonneg_left hv hs0)
    _ = E := by ring

/-- A function has a continuous restriction to the closed interval and
explicit first and second derivatives, with a curvature bound on the interior. -/
def SliceRegular (f : ℝ → ℝ) (a b M : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    ContinuousOn f (Icc a b) ∧
    (∀ x ∈ interior (Icc a b), HasDerivAt f (f₁ x) x) ∧
    (∀ x ∈ interior (Icc a b), HasDerivAt f₁ (f₂ x) x) ∧
    (∀ x ∈ interior (Icc a b), |f₂ x| ≤ M)

/-- The one-dimensional calculus result in slice form. -/
theorem slice_error (f : ℝ → ℝ) (a b M s : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : SliceRegular f a b M) :
    |f (blend s a b) - blend s (f a) (f b)| ≤ M * (b-a)^2/8 := by
  obtain ⟨f₁, f₂, hc, h₁, h₂, hbound⟩ := hf
  exact interpolation_uniform f f₁ f₂ a b M s hab hM hs0 hs1 hc h₁ h₂ hbound

/-- Four-corner bilinear interpolant of f on [a,b] × [c,d]. -/
def bilinear (f : ℝ → ℝ → ℝ) (a b c d s t : ℝ) : ℝ :=
  blend s (blend t (f a c) (f a d)) (blend t (f b c) (f b d))

/-- Complete two-dimensional interpolation error bound.
Only coordinatewise second derivative bounds are required, no mixed
derivative bound. Each horizontal slice is regular on [a,b];
vertical slices are regular on [c,d] (only endpoints a,b are used).
The inequality itself is derived, not supplied as a hypothesis. -/
theorem bilinear_uniform (f : ℝ → ℝ → ℝ)
    (a b c d Mx My s t : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hMx : 0 ≤ Mx) (hMy : 0 ≤ My)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : ∀ y ∈ Icc c d, SliceRegular (fun x => f x y) a b Mx)
    (hy : ∀ x ∈ Icc a b, SliceRegular (f x) c d My) :
    |f (blend s a b) (blend t c d) - bilinear f a b c d s t|
      ≤ (Mx * (b-a)^2 + My * (d-c)^2)/8 := by
  let y := blend t c d
  have hyMem : y ∈ Icc c d := blend_mem c d t hcd ht0 ht1
  have hfirst : |f (blend s a b) y - blend s (f a y) (f b y)|
      ≤ Mx * (b-a)^2/8 :=
    slice_error (fun x => f x y) a b Mx s hab hMx hs0 hs1 (hx y hyMem)
  have hleft : |f a y - blend t (f a c) (f a d)| ≤ My * (d-c)^2/8 :=
    slice_error (f a) c d My t hcd hMy ht0 ht1 (hy a ⟨le_rfl, hab⟩)
  have hright : |f b y - blend t (f b c) (f b d)| ≤ My * (d-c)^2/8 :=
    slice_error (f b) c d My t hcd hMy ht0 ht1 (hy b ⟨hab, le_rfl⟩)
  have hsecond : |blend s (f a y) (f b y) - bilinear f a b c d s t|
      ≤ My * (d-c)^2/8 :=
    blend_error s _ _ _ _ _ hs0 hs1 hleft hright
  change |f (blend s a b) y - bilinear f a b c d s t|
    ≤ (Mx * (b-a)^2 + My * (d-c)^2)/8
  calc
    _ = |(f (blend s a b) y - blend s (f a y) (f b y)) +
          (blend s (f a y) (f b y) - bilinear f a b c d s t)| := by
      congr 1
      ring
    _ ≤ |f (blend s a b) y - blend s (f a y) (f b y)| +
        |blend s (f a y) (f b y) - bilinear f a b c d s t| := abs_add_le _ _
    _ ≤ Mx * (b-a)^2/8 + My * (d-c)^2/8 := add_le_add hfirst hsecond
    _ = _ := by ring

/-- End-to-end cell acceptance directly from the slice hypotheses. -/
theorem bilinear_accept (f : ℝ → ℝ → ℝ)
    (a b c d Mx My s t eps : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hMx : 0 ≤ Mx) (hMy : 0 ≤ My)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : ∀ y ∈ Icc c d, SliceRegular (fun x => f x y) a b Mx)
    (hy : ∀ x ∈ Icc a b, SliceRegular (f x) c d My)
    (hbudget : Mx * (b-a)^2 + My * (d-c)^2 ≤ 8*eps) :
    |f (blend s a b) (blend t c d) - bilinear f a b c d s t| ≤ eps := by
  have h := bilinear_uniform f a b c d Mx My s t hab hcd hMx hMy
    hs0 hs1 ht0 ht1 hx hy
  linarith only [h, hbudget]

/-- Weighted empirical loss. Weights need not be normalised for the theorem;
for a probability-weighted risk, choose nonnegative weights summing to one. -/
def weightedLoss {ι Z Θ : Type*} (S : Finset ι) (w : ι → ℝ)
    (z : ι → Z) (loss : Θ → Z → ℝ) (θ : Θ) : ℝ :=
  ∑ i ∈ S, w i * loss θ (z i)

/-- A finite weighted coreset certificate. Replace each example by a
representative; repeated representatives can be combined by adding weights.
Lipschitz control must hold for the actual data metric and each model parameter. -/
theorem representative_loss_bound {ι Z Θ : Type*} [MetricSpace Z]
    (S : Finset ι) (w : ι → ℝ) (z r : ι → Z)
    (loss : Θ → Z → ℝ) (θ : Θ) (K : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hLip : ∀ i ∈ S, |loss θ (z i) - loss θ (r i)| ≤ K * dist (z i) (r i)) :
    |weightedLoss S w z loss θ - weightedLoss S w r loss θ|
      ≤ ∑ i ∈ S, w i * (K * dist (z i) (r i)) := by
  unfold weightedLoss
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact weighted_finset_bound S w
    (fun i => loss θ (z i) - loss θ (r i))
    (fun i => K * dist (z i) (r i)) hw hLip

/-- Any eta-approximate minimizer of the compressed objective has
full-objective excess at most 2 delta + eta versus any reference parameter.
No assumption of convexity or existence of an exact minimizer is needed. -/
theorem optimization_transfer {Θ : Type*} (F G : Θ → ℝ)
    (θhat θref : Θ) (δ η : ℝ)
    (happrox : ∀ θ, |F θ - G θ| ≤ δ)
    (hfit : G θhat ≤ G θref + η) :
    F θhat ≤ F θref + 2*δ + η := by
  have hh := (abs_le.mp (happrox θhat)).2
  have hr := (abs_le.mp (happrox θref)).1
  linarith only [hh, hr, hfit]

/-- Connect geometry, loss preservation, and optimization in one statement. -/
theorem coreset_optimization_transfer {ι Z Θ : Type*} [MetricSpace Z]
    (S : Finset ι) (w : ι → ℝ) (z r : ι → Z)
    (loss : Θ → Z → ℝ) (θhat θref : Θ) (K δ η : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hLip : ∀ θ i, i ∈ S →
      |loss θ (z i) - loss θ (r i)| ≤ K * dist (z i) (r i))
    (hbudget : (∑ i ∈ S, w i * (K * dist (z i) (r i))) ≤ δ)
    (hfit : weightedLoss S w r loss θhat ≤ weightedLoss S w r loss θref + η) :
    weightedLoss S w z loss θhat ≤ weightedLoss S w z loss θref + 2*δ + η := by
  apply optimization_transfer (weightedLoss S w z loss) (weightedLoss S w r loss)
    θhat θref δ η
  · intro θ
    exact le_trans (representative_loss_bound S w z r loss θ K hw
      (fun i hi => hLip θ i hi)) hbudget
  · exact hfit

#print axioms blend_mem
#print axioms blend_error
#print axioms slice_error
#print axioms bilinear_uniform
#print axioms bilinear_accept
#print axioms representative_loss_bound
#print axioms optimization_transfer
#print axioms coreset_optimization_transfer

end Dunkley

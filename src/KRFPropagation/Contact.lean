import KRFPropagation.Polynomial

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Propagation
open Harnack Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 800000

theorem local_compare {a b R : ℝ} (ha : 0 < a) (hb : a/2 < b) (he : R*b^2 ≤ 1) :
    0 ≤ poly (a⁻¹*b) + (-a^2)*R := by
  have hb' : 1/2 ≤ a⁻¹*b := by rw [inv_mul_eq_div, le_div_iff₀ ha]; linarith
  have h := poly_majorant hb'
  have hq := mul_le_mul_of_nonneg_left (he.trans h) (sq_nonneg a)
  rw [show a^2*(poly (a⁻¹*b)*(a⁻¹*b)^2) = poly (a⁻¹*b)*b^2 by field_simp] at hq
  apply nonneg_of_mul_nonneg_left _ (show 0 < b^2 from pow_pos (by linarith) _)
  linarith only [hq]

omit [I.Boundaryless] [T2Space M] [CompleteSpace E] in
theorem contact {R : ℝ → M → ℝ} {d C : ℝ} (j : ScalarJet S t x f r)
    (u : ScalarJet S t x R d) (hd : d ≤ C * (R t x)^2)
    (ha : 0 < f t x) (he : R t x * (f t x)^2 = 1)
    (hx : ∀ᶠ y in 𝓝 x, 0 < f t y → R t y * (f t y)^2 ≤ 1)
    (ht : ∀ᶠ s in 𝓝[<] t, 0 < f s x → R s x * (f s x)^2 ≤ 1) :
    -2 * f t x * r ≤ C + 32 * slopeSq (S.metric t) (f t) x := by
  let a := f t x
  have hh : a⁻¹ * f t x = 1 := inv_mul_cancel₀ ha.ne'
  have b := (poly_jet (scale j a⁻¹) hh).add (scale u (-a^2))
  rw [slope_scale j.reg] at b
  have hmin := b.minimum (by rw [hh, poly_one]; dsimp [a]; linarith only [he])
    (by
      filter_upwards [hx,j.reg.first.self_of_nhds.continuousAt.eventually
        (lt_mem_nhds (show a/2 < f t x by unfold a; linarith))] with y hy hg
      exact local_compare ha hg (hy (by unfold a at hg; linarith)))
    (by
      filter_upwards [ht,mem_nhdsWithin_of_mem_nhds (j.eqn.1.continuousAt.eventually
        (lt_mem_nhds (show a/2 < f t x by unfold a; linarith)))] with s hs hg
      exact local_compare ha hg (hs (by unfold a at hg; linarith)))
  have hb := mul_le_mul_of_nonneg_left hmin (sq_nonneg a)
  have hc := mul_le_mul_of_nonneg_left hd (show 0 ≤ a^4 by positivity)
  rw [show a^4*(C*R t x^2) = C*(R t x*a^2)^2 by ring,he] at hc
  have e : 0 < a := ha
  field_simp at hb
  unfold a at *
  linarith only [hb,hc]

end Propagation
end AncientKRF

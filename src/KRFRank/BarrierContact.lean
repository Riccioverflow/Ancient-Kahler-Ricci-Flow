import KRFRank.BarrierHigh
import KRFJets.Minimum

/-! # A strict local upper support for the weighted parabolic equation -/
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

namespace ParabolicComparison
open Harnack hiding clock
open Harnack.Height Harnack.Jets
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

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

open Propagation

variable {K D P ε : ℝ} {m : ℕ}


theorem strict_rate {c a z R v : ℝ} (p : Parameters K P m D ε) (hc : 0 < c) (hz : 0 < z)
    (hr : c^2 * R ≤ 5/4 + 2^m * a) (hv : ((2:ℝ)^m*a - 4^m*ε) * z ≤ c^2*v) :
    R * ((c^3)⁻¹ * z) < (3/2:ℝ) * (c^3)⁻¹ / c^2 * z + (c^3)⁻¹ * v := by
  field_simp
  linarith only [hz,mul_le_mul_of_nonneg_right hr hz.le,
    mul_le_mul_of_nonneg_right p.loss hz.le,hv]

omit [I.Boundaryless] [T2Space M] in
theorem no_contact {d : ℝ → M → ℝ} {v η a : ℝ} (h : Parameters K P m D ε)
    (ht : t < 0) (ha : a < t) (he : 0 < η)
    (u : Upper S m D ε d t x f v)
    (hr : clock t ^ 2 * S.scalar t x ≤ 5/4 + 2^m * rate (ratio D d t x))
    {Q : ℝ → M → ℝ} (j : ScalarJet S t x Q (S.scalar t x * Q t x))
    (hz : Q t x = η * barrier m D d t x)
    (hm : ∀ s ∈ Icc a t, ∀ y, Q s y ≤ η * barrier m D d s y) : False := by
  have hc := clock_pos ht.le
  have hp : 0 < f t x := by
    rw [u.eq]
    exact pow_pos (zero_lt_one.trans_le (one_le _)) _
  have hv := mul_lt_mul_of_pos_left (strict_rate h hc hp hr u.lower) he
  have jv := u.jet.weight _ (clock_cube ht.le)
  have jc := (scale jv η).add (scale j (-1))
  have q : Q t x = η * ((clock t ^ 3)⁻¹ * f t x) := by rw [hz,barrier,u.eq]
  have hu (s : ℝ) (hs : s ∈ Icc a t) (y : M)
      (hy : profile (ratio D d s y) ^ (2^m:ℕ) ≤ f s y) :
      0 ≤ η * ((clock s ^ 3)⁻¹ * f s y) + -1 * Q s y := by
    have h₁ := (hm s hs y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr
        (pow_nonneg (clock_pos (hs.2.trans ht.le)).le _))) he.le)
    linarith only [h₁]
  have mn := jc.minimum (by rw [q]; ring)
    (u.spatial.mono fun y hy => hu t ⟨ha.le,le_rfl⟩ y hy) (by
      have ht₁ : ∀ᶠ s in 𝓝[<] t, a < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
      have ht₂ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
      filter_upwards [u.past,ht₁,ht₂] with s hs h₁ h₂
      exact hu s ⟨h₁.le,h₂.le⟩ x hs)
  rw [q] at mn
  linarith only [hv,mn]

end ParabolicComparison
end AncientKRF
end

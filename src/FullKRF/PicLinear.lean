import FullKRF.PicDeform
import FullKRF.PicRicciJets
import FullKRF.PicTime

/-! # The time derivative of linear curvature tests on constrained pairs -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform
open DifferentialGeometry.Analysis.Parabolic

variable {a c : ℝ} {D : ℝ → ℝ → ℂ → Prop}

def upper (G : SmoothRiemannianMetric Iₙ M) (a b c : ℝ) (u v : Cx) :=
  a * value (metricRm04 G x) u v + b * (rho G u + rho G v) + c * metricScalarAt G x

def accepts (D : ℝ → ℝ → ℂ → Prop) (G : SmoothRiemannianMetric Iₙ M) (u v : Cx) :=
  D (mag G u) (mag G v) (bil G (starVec u) v)

def supports (D : ℝ → ℝ → ℂ → Prop) (G : SmoothRiemannianMetric Iₙ M) (a b c : ℝ) :=
  ∀ x : M, ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
    accepts D G u v → upper G a b c u v ≤ 0

def lapRho (S : SolutionFamily (I := Iₙ) (M := M)) (t : ℝ) (u : Cx) :=
  lapRic S t x u.1 u.1 + lapRic S t x u.2 u.2

def spatial (S : SolutionFamily (I := Iₙ) (M := M)) (t a b c : ℝ) (u v : Cx) :=
  a * value (roughLap0SField (S.metric t) (metricRm04 (S.metric t)) x) u v +
    b * (lapRho S t u + lapRho S t v) +
    c * laplacian (leviCivitaConnection (S.metric t)) (S.metric t) (S.scalar t) x

def source (G : SmoothRiemannianMetric Iₙ M) (a b c : ℝ) (u v : Cx) :=
  -(2*a) * value (curvatureQuadraticCombination G (metricRm04 G) x) u v +
    2*b * (con G u + con G v) + 2*c * normSq0S G x 2 (metricRicciAt G x)

theorem rho_time (P : PastGauge F.S) (ht : t < 0)
    (hr : RealPropagation.RicNonneg (gₜ) x) (u : Cx) :
    HasDerivAt (fun r => rho (F.S.metric r) (travel P t r u))
      (lapRho F.S t u + 2 * con (gₜ) u) t := by
  refine ((ricci_move P ht hr u.1).add (ricci_move P ht hr u.2)).congr_deriv ?_
  unfold lapRho con
  ring

theorem speed (P : PastGauge F.S) (ht : t < 0)
    (hr : RealPropagation.RicNonneg (gₜ) x) (a b c : ℝ) (u v : Cx) :
    HasDerivAt (fun r => upper (F.S.metric r) a b c (travel P t r u) (travel P t r v))
      (spatial F.S t a b c u v + source (gₜ) a b c u v) t := by
  refine ((((value_time P ht u v).const_mul a).add
    (((rho_time P ht hr u).add (rho_time P ht hr v)).const_mul b)).add
      ((scalar_rate F ht x).const_mul c)).congr_deriv ?_
  unfold spatial source
  change _ + _ + c * (_ + 2 * normSq0S (gₜ) x 2 (metricRicciAt (gₜ) x)) = _
  ring

theorem time (ht : t < 0) (hr : RealPropagation.RicNonneg (gₜ) x)
    (hu : accepts D (gₜ) u v) (hz : upper (gₜ) a b c u v = 0)
    (hp : ∀ᶠ s in 𝓝[<] t, supports D (F.S.metric s) a b c) :
    0 ≤ spatial F.S t a b c u v + source (gₜ) a b c u v := by
  obtain ⟨P⟩ := F.past_gauge
  have hx := (speed P ht hr a b c u v).neg
  have he (s : ℝ) : starVec (travel P t s u) = travel P t s (starVec u) := by
    simp [starVec,travel,move]
  have h := deriv_nonpos_of_eventually_le_left hx.differentiableAt (by
    filter_upwards [hp,self_mem_nhdsWithin] with s hs hs'
    have hst := (show s < t from hs').le.trans ht.le
    simp only [Pi.neg_apply,travel_self,hz,neg_le_neg_iff]
    apply hs
    rw [accepts,he,travel_mag P ht.le hst,travel_mag P ht.le hst,travel_bil P ht.le hst]
    exact hu)
  rw [hx.deriv] at h
  exact neg_nonpos.mp h

end Deform

end Isotropic

end Paper
end AncientKRF
end

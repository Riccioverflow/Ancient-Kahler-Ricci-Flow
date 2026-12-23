import FullKRF.PicBounds

/-! # Isotropic-pair testing of weak PIC₂ on a real tangent space -/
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

def sec (G : SmoothRiemannianMetric (𝓡 n) M) (u v : Cx) :=
  (extendCurvature (paperRm G x) (starVec u) (starVec v) u v).re

def test (G : SmoothRiemannianMetric (𝓡 n) M) (α δ : ℝ) (u v : Cx) :=
  sec G u v + α * ‖bil G u v‖^2 + δ * (mag G u * mag G v)

def Good (G : SmoothRiemannianMetric (𝓡 n) M) (x : M) (α δ : ℝ) :=
  ∀ u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x,
    bil G u u = 0 → 0 ≤ test G α δ u v

omit [SigmaCompactSpace M]

theorem sec_lift (G : SmoothRiemannianMetric (𝓡 n) M)
    (e : Module.Basis (Fin d) ℝ Tx) (z w : Vec (Fin d)) :
    sec G (lift e z) (lift e w) = (coordinates G e).sec z w := by
  simp only [sec,coordinates,Form.sec,frame,lift_star]

theorem sec_cast (G : SmoothRiemannianMetric (𝓡 n) M) (u v : Cx) :
    extendCurvature (paperRm G x) u v (starVec u) (starVec v) = (sec G u v : ℂ) := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  rw [sec_lift,Form.sec_cast,Form.swap]
  simp only [coordinates,frame,lift_star]

theorem test_lift (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (z w : Vec (Fin d)) :
    test G α δ (lift e z) (lift e w) = (coordinates G e).test α δ z w := by
  rw [test,sec_lift,bil_lift he,mag_lift he,mag_lift he]
  rfl

theorem Good.frame_test (h : Good G x α δ)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∀ z w, z ⬝ᵥ z = 0 → 0 ≤ (coordinates G e).test α δ z w := by
  intro z w hz
  rw [← test_lift he]
  exact h _ _ ((bil_lift he z z).trans hz)

theorem pic2_iff (G : SmoothRiemannianMetric (𝓡 n) M) (x : M) :
    PIC2 (paperRm G x) ↔ ∀ u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x, bil G u u = 0 → 0 ≤ sec G u v := by
  constructor
  · intro h u v _
    obtain ⟨r,hr,he⟩ := h u v
    rw [sec_cast,Complex.ofReal_inj] at he
    exact he.symm ▸ hr
  intro h u v
  refine ⟨sec G u v,?_,sec_cast G u v⟩
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  have hh : (coordinates G e).Supports 0 := by
    apply Form.supports_of_null
    intro a b ha
    rw [zero_mul,add_zero,← sec_lift]
    exact h _ _ ((bil_lift he a a).trans ha)
  simpa only [sec_lift,zero_mul,add_zero] using hh z w

end Isotropic

end Paper
end AncientKRF
end

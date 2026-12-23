import FullKRF.PicComplex
import FullKRF.PicArea
import FullKRF.Isotropic
import KRFRank.HermitianContraction

/-! # Complex bilinear products and lengths in an orthonormal frame -/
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

def mag (G : SmoothRiemannianMetric (𝓡 n) M) (u : Cx) : ℝ :=
  G.inner x u.1 u.1 + G.inner x u.2 u.2

def bil (G : SmoothRiemannianMetric (𝓡 n) M) (u v : Cx) : ℂ :=
  ⟨G.inner x u.1 v.1 - G.inner x u.2 v.2,G.inner x u.1 v.2 + G.inner x u.2 v.1⟩

omit [SigmaCompactSpace M] [T2Space M]

theorem bil_zero : bil G u v = 0 ↔ BilinearOrthogonal G x u v := by
  rw [Complex.ext_iff]
  simp [bil,BilinearOrthogonal,sub_eq_zero]

theorem mag_nonneg (G : SmoothRiemannianMetric (𝓡 n) M) (u : Cx) :
    0 ≤ mag G u := by
  have h (a : Tx) : 0 ≤ G.inner x a a := by
    by_cases ha : a = 0
    · simp [ha]
    exact (G.pos x a ha).le
  exact add_nonneg (h _) (h _)

theorem lift_onto (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (u : Cx) : ∃ z, lift e z = u := by
  refine ⟨fun i => ⟨G.inner x (e i) u.1,G.inner x (e i) u.2⟩,?_⟩
  simp only [lift,orth_coordinates e he,Prod.mk.eta]

theorem inner_sum (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (a b : Fin d → ℝ) :
    G.inner x (∑ i, a i • e i) (∑ i, b i • e i) = ∑ i, a i * b i := by
  simp [map_sum,he,smul_eq_mul,mul_comm]

theorem bil_lift (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (z w : Vec (Fin d)) : bil G (lift e z) (lift e w) = z ⬝ᵥ w := by
  apply Complex.ext <;> simp only [bil,lift,inner_sum he,dotProduct,Complex.re_sum,Complex.im_sum,
    Complex.mul_re,Complex.mul_im,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem mag_lift (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (z : Vec (Fin d)) : mag G (lift e z) = mass z := by
  rw [mass,← bil_lift he,lift_star]
  simp [mag,bil,starVec]

end Isotropic

end Paper
end AncientKRF
end

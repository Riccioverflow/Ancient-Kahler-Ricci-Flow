import FullKRF.PicRicciFrame

/-! # The deformed curvature on normalized tangent pairs -/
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

structure Balanced (G : SmoothRiemannianMetric Iₙ M) (u v : Cx) : Prop where
  first : mag G u = 1
  second : mag G v = 1
  perp : bil G (starVec u) v = 0

def rho (G : SmoothRiemannianMetric Iₙ M) (u : Cx) :=
  ricciTensor G x u.1 u.1 + ricciTensor G x u.2 u.2

def con (G : SmoothRiemannianMetric Iₙ M) (u : Cx) :=
  curvatureRicciContractionAt G x (vec2 u.1 u.1) + curvatureRicciContractionAt G x (vec2 u.2 u.2)

def pinch (G : SmoothRiemannianMetric Iₙ M) (s : ℝ) (u v : Cx) :=
  sec G u v - s * (rho G u + rho G v) + s^2 * metricScalarAt G x

def Holds (G : SmoothRiemannianMetric Iₙ M) (s : ℝ) :=
  ∀ x : M, ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x, Balanced G u v → 0 ≤ pinch G s u v

omit [SigmaCompactSpace M]
variable {l : Fin d → ℝ}

omit [T2Space M] in
theorem lift_balanced (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (z w : Vec (Fin d)) : Balanced G (lift e z) (lift e w) ↔ Ortho z w := by
  have h₁ := mag_lift he z
  have h₂ := mag_lift he w
  have h₃ := bil_lift he (star z) w
  rw [lift_star] at h₃
  constructor
  · exact fun h => ⟨h₁.symm.trans h.first,h₂.symm.trans h.second,h₃.symm.trans h.perp⟩
  exact fun h => ⟨h₁.trans h.first,h₂.trans h.second,h₃.trans h.perp⟩

theorem rho_lift (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (e i) = l i • e i) (z : Vec (Fin d)) :
    rho G (lift e z) = (diag l (star z) z).re := by
  simp only [rho,lift,ric_sum he hl]
  simp [diag,act,dotProduct,Complex.mul_re,Complex.mul_im,
    Finset.sum_add_distrib]

theorem con_lift (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (e i) = l i • e i) (z : Vec (Fin d)) :
    con G (lift e z) = (weighted (coordinates G e) l (star z) z).re := by
  have hn (a y u v : Tx) : paperRm G x (-a) y u v = -paperRm G x a y u v :=
    neg₁ (Eternal.algebraic _ _) _ _ _ _
  simp only [con,contraction_in_eigenframe G x e l he hl,weighted,coordinates,frame_cross,
    Complex.re_sum,Complex.re_ofReal_mul,lift_star,starVec,interlace,extendPair,
    Complex.add_re,Complex.sub_re,Complex.I_mul_re,Complex.ofReal_im,
    Complex.ofReal_re,hn,mul_zero,Finset.sum_const_zero,neg_zero,add_zero,sub_neg_eq_add,mul_add,
    Finset.sum_add_distrib]

theorem pinch_lift (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (e i) = l i • e i) (ht : tr l = metricScalarAt G x)
    {z w : Vec (Fin d)} (h : Ortho z w) :
    pinch G s (lift e z) (lift e w) = (deformed (coordinates G e) l s).sec z w := by
  rw [h.test,pinch,sec_lift,rho_lift he hl,rho_lift he hl,ht]

theorem positive (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (e i) = l i • e i) (ht : tr l = metricScalarAt G x)
    (h : Holds G s) : (deformed (coordinates G e) l s).PositiveCone := by
  apply of_ortho
  intro z w hh
  rw [← pinch_lift he hl ht hh]
  exact h x _ _ ((lift_balanced he z w).mpr hh)

end Deform

end Isotropic

end Paper
end AncientKRF
end

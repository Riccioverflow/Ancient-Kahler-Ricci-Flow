import FullKRF.PicLinear

/-! # Second derivatives for linear curvature tests with fixed Gram data -/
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

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M} {f : M → ℝ}

variable {a c : ℝ} {P : ℝ → ℝ → ℂ → Prop}
omit [SigmaCompactSpace M]

theorem scale_second {p : ℝ → ℝ} {r : ℝ} (k : ℝ) (hp : AtSecond p r) :
    AtSecond (fun t => k * p t) (k * r) := by
  obtain ⟨l,hl,h⟩ := hp
  exact ⟨fun s => k * l s,hl.mono fun _ ht => ht.const_mul k,h.const_mul k⟩

def hessRho (G : SmoothRiemannianMetric Iₙ M) (r : Tx) (u : Cx) :=
  hessRic G x r u.1 + hessRic G x r u.2

def hess (G : SmoothRiemannianMetric Iₙ M) (a b c : ℝ) (u v : Cx) (r : Tx) :=
  a * combine (hess4 G x r) u v + b * (hessRho G r u + hessRho G r v) +
    c * G.inner x (leviCivitaConnection G (gradientFun G (metricScalarAt G)) x r) r

theorem along (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    (z w : TangentSpace Iₙ (γ 0) × TangentSpace Iₙ (γ 0))
    (hf : Regular G (γ 0) (metricScalarAt G)) (hs : supports P G a b c)
    (hu : accepts P G z w) (hm : upper G a b c z w = 0) :
    hess G a b c z w (mfderiv Iᵣ Iₙ γ 0 (1:ℝ)) ≤ 0 := by
  obtain ⟨A,ha,hA⟩ := transport G hγ z.1
  obtain ⟨B,hb,hB⟩ := transport G hγ z.2
  obtain ⟨C,hc,hC⟩ := transport G hγ w.1
  obtain ⟨D,hd,hD⟩ := transport G hγ w.2
  have hh := second_add
    (second_add (scale_second a (second_value hγ hgeo hA hB hC hD))
      (scale_second b (second_add (second_add (second_ric hγ hgeo hA) (second_ric hγ hgeo hB))
        (second_add (second_ric hγ hgeo hC) (second_ric hγ hgeo hD)))))
    (scale_second c (Orthogonal.scalar_second hγ hgeo hf))
  rw [ha,hb,hc,hd,Prod.mk.eta,Prod.mk.eta] at hh
  apply hh.nonpos
  change ∀ᶠ t in 𝓝 (0:ℝ), upper G a b c (A t,B t) (C t,D t) ≤
    upper G a b c (A 0,B 0) (C 0,D 0)
  rw [ha,hb,hc,hd,Prod.mk.eta,Prod.mk.eta,hm]
  filter_upwards [Orthogonal.inner_near hγ hA hA,Orthogonal.inner_near hγ hB hB,
    Orthogonal.inner_near hγ hC hC,Orthogonal.inner_near hγ hD hD,
    Orthogonal.inner_near hγ hA hC,Orthogonal.inner_near hγ hA hD,
    Orthogonal.inner_near hγ hB hC,Orthogonal.inner_near hγ hB hD]
    with t e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  apply hs
  simp only [accepts,mag,bil,starVec,map_neg,neg_apply,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,ha,hb,hc,hd]
  simpa only [accepts,mag,bil,starVec,map_neg,neg_apply] using hu

end Deform

end Isotropic

end Paper
end AncientKRF
end

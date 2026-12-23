import FullKRF.PicTransport
import FullKRF.PicReal

/-! # Spatial comparison on the null cone via parallel pairs -/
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
local notation "Iₙ" => (𝓡 n)
variable {γ : ℝ → M} {f : M → ℝ}

omit [SigmaCompactSpace M]

theorem second_value (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    {A B C D : ∀ s, TangentSpace Iₙ (γ s)}
    (ha : fixed G γ A) (hb : fixed G γ B) (hc : fixed G γ C) (hd : fixed G γ D) :
    AtSecond (fun s => value (metricRm04 G (γ s)) (A s,B s) (C s,D s))
      (combine (hess4 G (γ 0) (mfderiv Iᵣ Iₙ γ 0 (1:ℝ))) (A 0,B 0) (C 0,D 0)) := by
  simp only [value_real,combine]
  refine second_add (second_sub (second_sub ?_ ?_) (second_sub ?_ ?_))
    (second_add (second_add ?_ ?_) (second_add ?_ ?_))
  all_goals apply second_four hγ hgeo <;> assumption

theorem compare_along (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    (z w : TangentSpace Iₙ (γ 0) × TangentSpace Iₙ (γ 0))
    (hf : Regular G (γ 0) f) (hz : bil G z z = 0)
    (hm : test G (f (γ 0)) δ z w = 0)
    (hs : ∀ᶠ y in 𝓝 (γ 0), Good G y (f y) δ) :
    let r := mfderiv Iᵣ Iₙ γ 0 (1:ℝ)
    combine (hess4 G (γ 0) r) z w ≤
      G.inner (γ 0) (leviCivitaConnection G (gradientFun G f) (γ 0) r) r *
        ‖bil G z w‖^2 := by
  obtain ⟨A,ha,hA⟩ := transport G hγ z.1
  obtain ⟨B,hb,hB⟩ := transport G hγ z.2
  obtain ⟨C,hc,hC⟩ := transport G hγ w.1
  obtain ⟨D,hd,hD⟩ := transport G hγ w.2
  have d := second_value hγ hgeo hA hB hC hD
  rw [ha,hb,hc,hd,Prod.mk.eta,Prod.mk.eta] at d
  have dd := Orthogonal.subtract_second d (Orthogonal.scalar_second hγ hgeo hf) (‖bil G z w‖^2)
  apply sub_nonpos.mp
  apply dd.nonpos
  change ∀ᶠ s in 𝓝 (0:ℝ),
    value (metricRm04 G (γ s)) (A s,B s) (C s,D s) - f (γ s) * ‖bil G z w‖^2 ≤
    value (metricRm04 G (γ 0)) (A 0,B 0) (C 0,D 0) - f (γ 0) * ‖bil G z w‖^2
  filter_upwards [hγ.continuous.continuousAt.eventually hs,
    Orthogonal.inner_near hγ hA hA,Orthogonal.inner_near hγ hB hB,
    Orthogonal.inner_near hγ hC hC,Orthogonal.inner_near hγ hD hD,
    Orthogonal.inner_near hγ hA hB,Orthogonal.inner_near hγ hB hA,
    Orthogonal.inner_near hγ hA hC,Orthogonal.inner_near hγ hA hD,
    Orthogonal.inner_near hγ hB hC,Orthogonal.inner_near hγ hB hD] with s h e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
  have hzero : bil G (A s,B s) (A s,B s) = 0 := by
    simpa only [bil,e₁,e₂,e₅,e₆,ha,hb] using hz
  have he := h (A s,B s) (C s,D s) hzero
  rw [value_rm,value_rm,ha,hb,hc,hd,Prod.mk.eta,Prod.mk.eta]
  simp only [test,mag,bil,e₁,e₂,e₃,e₄,e₇,e₈,e₉,e₁₀,ha,hb,hc,hd] at he hm ⊢
  linarith only [he,hm]

end Isotropic

end Paper
end AncientKRF
end

import FullKRF.PicMixedPlane
import FullKRF.PicMixedScalar
import KRFRank.DerivativePaper

/-! # Mixed first derivatives along a geodesic at a null plane -/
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

local notation "V₀" => TangentSpace Iₙ (γ 0)
local notation "v₀" => mfderiv Iᵣ Iₙ γ 0 (1:ℝ)
variable {P W Z D : ∀ s, TangentSpace (𝓡 n) (γ s)}

omit [SigmaCompactSpace M] in
theorem paper_second (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    (hp : fixed G γ P) (hw : fixed G γ W) (hz : fixed G γ Z) (hd : fixed G γ D) :
    AtSecond (fun s => paperRm G (γ s) (P s) (W s) (Z s) (D s))
      (-hess4 G (γ 0) v₀ (P 0) (W 0) (Z 0) (D 0)) := by
  obtain ⟨l,hl,hl'⟩ := second_four hγ hgeo hp hw hz hd
  exact ⟨-l,hl.mono (fun _ he => he.neg),hl'.neg⟩

omit [SigmaCompactSpace M] in
theorem paper_first (hγ : ContMDiff Iᵣ Iₙ ∞ γ)
    (hp : fixed G γ P) (hw : fixed G γ W) (hz : fixed G γ Z) (hd : fixed G γ D) :
    HasDerivAt (fun s => paperRm G (γ s) (P s) (W s) (Z s) (D s))
      (-dRm G (γ 0) v₀ (P 0) (W 0) (Z 0) (D 0)) 0 :=
  derivative_paper hγ hp.self_of_nhds hw.self_of_nhds hz.self_of_nhds hd.self_of_nhds

variable [NeZero n]

theorem zero_real_second (h : WeakPIC2 F) (ht : t < 0)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) (gₜ) γ)
    (hp : fixed (gₜ) γ P) (hw : fixed (gₜ) γ W)
    (he : paperRm (gₜ) (γ 0) (P 0) (W 0) (P 0) (W 0) = 0) :
    AtSecond (fun s => value (metricRm04 (gₜ) (γ s)) (P s,0) (W s,0)) 0 := by
  have hz : sec (gₜ) (x := γ 0) (P 0,P 0) (W 0,W 0) = 0 := by
    simp only [sec_combine,combine,he]; ring
  have hh := null_second h ht hz v₀
  simp only [combine] at hh
  have hv := second_four hγ hgeo hp hw hp hw
  have hf : hess4 (gₜ) (γ 0) v₀ (P 0) (W 0) (P 0) (W 0) = 0 := by linarith only [hh]
  rw [hf] at hv
  simp only [value_rm,real_sec,paperRm,neg_neg]
  exact hv

theorem mixed_real_along (h : WeakPIC2 F) (ht : t < 0)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) (gₜ) γ)
    (hp : fixed (gₜ) γ P) (hw : fixed (gₜ) γ W) (hd : fixed (gₜ) γ D)
    (he : paperRm (gₜ) (γ 0) (P 0) (W 0) (P 0) (W 0) = 0) :
    dRm (gₜ) (γ 0) v₀ (P 0) (W 0) (D 0) (W 0) = 0 := by
  have hf := zero_real_second h ht hγ hgeo hp hw he
  exact neg_eq_zero.mp (zero_mixed hf (by rw [value_rm,real_sec,he,neg_zero])
    (paper_second hγ hgeo hp hw hd hw) (paper_first hγ hp hw hd hw)
    (paper_first hγ hd hw hd hw).continuousAt
    (fun s r => tilt_real (h t ht.le (γ s)) (P s) (W s) (D s) r))

theorem mixed_imaginary_along (h : WeakPIC2 F) (ht : t < 0)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) (gₜ) γ)
    (hp : fixed (gₜ) γ P) (hw : fixed (gₜ) γ W) (hz : fixed (gₜ) γ Z) (hd : fixed (gₜ) γ D)
    (he : paperRm (gₜ) (γ 0) (P 0) (W 0) (P 0) (W 0) = 0)
    (hi : paperRm (gₜ) (γ 0) (P 0) (Z 0) (P 0) (Z 0) = 0) :
    dRm (gₜ) (γ 0) v₀ (P 0) (W 0) (D 0) (Z 0) =
      dRm (gₜ) (γ 0) v₀ (P 0) (Z 0) (D 0) (W 0) := by
  have hf : AtSecond (fun s => value (metricRm04 (gₜ) (γ s)) (P s,0) (W s,Z s)) 0 := by
    have hh := second_add (zero_real_second h ht hγ hgeo hp hw he)
      (zero_real_second h ht hγ hgeo hp hz hi)
    simp only [value_rm,real_sec,zero_add] at hh
    simp only [value_rm,sec_one_real,neg_add]
    exact hh
  have hg := second_sub (paper_second hγ hgeo hp hz hd hw) (paper_second hγ hgeo hp hw hd hz)
  have hdg := (paper_first hγ hp hz hd hw).sub (paper_first hγ hp hw hd hz)
  have hq := ((paper_first hγ hd hw hd hw).add (paper_first hγ hd hz hd hz)).continuousAt
  have hh := zero_mixed hf (by rw [value_rm,sec_one_real,he,hi,zero_add,neg_zero])
    hg hdg hq (fun s r => tilt_imaginary (h t ht.le (γ s)) (P s) (W s) (Z s) (D s) r)
  linarith only [hh]


end Deform

end Isotropic

end Paper
end AncientKRF
end

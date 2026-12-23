import FullKRF.ObcScalar
import FullKRF.ObcReaction
import KRFRank.FrameTransport

/-! # Hessian comparison by simultaneous parallel translation -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


variable [I.Boundaryless] [T2Space M]
open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
variable {f : M → ℝ}

omit [T2Space M] in
theorem inner_near {U V : ∀ s, TangentSpace I (γ s)}
    (hγ : ContMDiff Iᵣ I ∞ γ)
    (hU : ∀ᶠ t in 𝓝 (0:ℝ), Stationary g γ U t)
    (hV : ∀ᶠ t in 𝓝 (0:ℝ), Stationary g γ V t) :
    ∀ᶠ t in 𝓝 (0:ℝ), g.inner (γ t) (U t) (V t) = g.inner (γ 0) (U 0) (V 0) := by
  obtain ⟨a,b,h₀,hi,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.and hV)
  have ht := Stationary.inner_const (g := g) (U := U) (V := V) (a := a) (b := b)
    hγ (fun _ h => (hs h).1) (fun _ h => (hs h).2)
  filter_upwards [hi] with t h
  rw [ht t h,ht 0 h₀]

variable [CompleteSpace E]

theorem compare_along (hk : IsKahler g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    (a b : TangentSpace I (γ 0))
    (hf : Regular g (γ 0) f)
    (hm : test g J (f (γ 0)) δ a b = 0)
    (hb : ∀ᶠ y in 𝓝 (γ 0), ∀ z w : TangentSpace I y, 0 ≤ test g J (f y) δ z w) :
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    lineHessian g J (γ 0) a b w ≤
      g.inner (γ 0) (leviCivitaConnection g (gradientFun g f) (γ 0) w) w *
        overlap g J a b := by
  obtain ⟨U,hu,hU⟩ := line_transport hk hγ a
  obtain ⟨V,hv,hV⟩ := line_transport hk hγ b
  have hp : transported g J γ U := hU.mono fun t h => ⟨h.1,h.2.1⟩
  have hq : transported g J γ V := hV.mono fun t h => ⟨h.1,h.2.1⟩
  have d := line_second hγ hgeo hp hq
  rw [hu,hv] at d
  have d' := subtract_second d (scalar_second hγ hgeo hf) (overlap g J a b)
  apply sub_nonpos.mp
  apply d'.nonpos
  have h₁ := inner_near hγ (hV.mono fun _ h => h.1) (hU.mono fun _ h => h.1)
  have h₂ := inner_near hγ (hV.mono fun _ h => h.1) (hU.mono fun _ h => h.2.1)
  change ∀ᶠ t in 𝓝 (0:ℝ), alongLine g J γ U V t - f (γ t) * overlap g J a b ≤
    alongLine g J γ U V 0 - f (γ 0) * overlap g J a b
  filter_upwards [hU,hV,h₁,h₂,hγ.continuous.continuousAt.eventually hb] with t ht hw h₃ h₄ hh
  have he := hh (U t) (V t)
  have ho : overlap g J (U t) (V t) = overlap g J a b := by
    unfold overlap
    rw [h₃,h₄,hu,hv]
  unfold test mass at he hm
  rw [ht.2.2,hw.2.2,ho] at he
  unfold alongLine
  rw [hu,hv]
  simp only [bisec,paperRm,metricRm04StandardAt_apply,metricRm04_apply] at he hm ⊢
  linarith only [he,hm]

end AncientKRF.Paper.Orthogonal
end

import FullKRF.PicTwistGerm

/-! # Gluing the two local choices on a simply connected manifold -/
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

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

omit [SigmaCompactSpace M]
structure TwistField (G : SmoothRiemannianMetric Iₙ M)
    (L : ∀ y : M, TangentSpace Iₙ y →L[ℝ] TangentSpace Iₙ y) : Prop where
  twist : ∀ y, Twist G (x := y) (L y)
  smooth : ∀ U V : SmoothField Iₙ M, ContMDiff Iₙ Iᵣ ∞
      (fun y => G.inner y (L y (U y)) (V y))

variable [T2Space (TangentBundle (𝓡 n) M)] [LocallyPathConnectedSpace M]

theorem twist_system (h : ParallelNull G)
    (hc : UniqueTwist G) (hn : ∀ x : M, ∃ P, Twist G (x := x) P) : System (TwistGerm G) := by
  constructor
  · intro x
    obtain ⟨s,hx,ho,_,X,hX⟩ := moving_frame h x
    obtain ⟨P,hp⟩ := hn x
    obtain ⟨f,hf,_⟩ := hX.extend_twist ho hx hp
    exact ⟨f,hf x hx⟩
  · intro x f hf
    exact eventually_eventually_nhds.mpr hf
  · intro x f k hf hk' he
    obtain ⟨s,hx,ho,_,X,hX⟩ := moving_frame h x
    have hn : ∀ᶠ y in 𝓝 x, y ∈ s ∧ TwistGerm G y f ∧ TwistGerm G y k :=
      (show ∀ᶠ y in 𝓝 x, y ∈ s from ho.mem_nhds hx).and
        ((eventually_eventually_nhds.mpr hf).and (eventually_eventually_nhds.mpr hk'))
    obtain ⟨V,⟨ho',hx',hv⟩,hV⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp hn
    have hX' : MovingFrame G V X :=
      ⟨fun y hy => hX.orth y (hV hy).1,
       fun y hy z hz => hX.move y (hV hy).1 z (hV hz).1⟩
    have hh := hX'.agree_twist hc hv.isConnected.isPreconnected (f := f) (k := k)
      (fun _ hy => (hV hy).2.1) (fun _ hy => (hV hy).2.2) hx' he
    filter_upwards [ho'.mem_nhds hx'] with y hy
    exact hh hy
  intro x
  obtain ⟨s,hx,ho,hs,X,hX⟩ := moving_frame h x
  refine ⟨s,hx,ho,?_,fun _ _ hf hk' _ hy he =>
    hX.agree_twist hc hs.isConnected.isPreconnected hf hk' hy he⟩
  intro y hy f hf
  exact hX.extend_twist ho hy hf.self_of_nhds.1

theorem twist_field [SimplyConnectedSpace M] (h : ParallelNull G)
    (hc : UniqueTwist G) (hn : ∀ x : M, ∃ P, Twist G (x := x) P) (hp : Twist G (x := x) P) :
    ∃ L, TwistField G L ∧ L x = P := by
  obtain ⟨s,hx,ho,_,X,hX⟩ := moving_frame h x
  obtain ⟨f,hf,h₀⟩ := hX.extend_twist ho hx hp
  obtain ⟨k,hk',he⟩ := (twist_system h hc hn).global (hf x hx)
  refine ⟨fun y => k y,⟨fun y => ?_,fun U V y => ?_⟩,hk'.trans h₀⟩
  · obtain ⟨l,hl,hel⟩ := he y
    have hb := hl.self_of_nhds.1
    rw [← hel.eq_of_nhds] at hb
    exact hb
  obtain ⟨l,hl,hel⟩ := he y
  refine (hl.self_of_nhds.2 U V).congr_of_eventuallyEq ?_
  filter_upwards [hel] with z hz
  exact congrArg (fun A : FEnd => G.inner z (A (U z)) (V z)) hz

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

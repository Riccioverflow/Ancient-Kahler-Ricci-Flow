import FullKRF.PicMetric
import KRFRank.PairRangeOver

/-! # Local parametrization of two complex unit spheres -/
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

open Harnack.Local
local notation "Iₙ" => (𝓡 n)
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Bₙ" => (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
variable {a : ℝ} {K : Set M} {Y : Type*}

def unitVec (G : SmoothRiemannianMetric Iₙ M) (u : Cx) : Cx :=
  (normalPair G x u.1 u.2 • u.1, normalPair G x u.1 u.2 • u.2)

def frameVec (G : SmoothRiemannianMetric Iₙ M) (L : Eₙ →ₗ[ℝ] Tx) (z : Bₙ) : Cx :=
  unitVec G (L z.1,L z.2)

def sphereData (G : SmoothRiemannianMetric Iₙ M) (x : M)
    (H : (TangentSpace Iₙ x × TangentSpace Iₙ x) → (TangentSpace Iₙ x × TangentSpace Iₙ x) → Y) :
    Set Y :=
  {y | ∃ u v, mag G u = 1 ∧ mag G v = 1 ∧ H u v = y}

omit [SigmaCompactSpace M] [T2Space M] in
theorem sphere_param (G : SmoothRiemannianMetric Iₙ M) (L : Eₙ →ₗ[ℝ] Tx)
    (hL : Function.Bijective L) (H : Cx → Cx → Y) :
    sphereData G x H = (fun z : Bₙ × Bₙ => H (frameVec G L z.1) (frameVec G L z.2)) ''
      ((Metric.sphere 0 1) ×ˢ Metric.sphere 0 1) := by
  have he (u : Cx) : mag G u = 1 ↔ u ∈ (frameVec G L) '' Metric.sphere 0 1 := by
    have hh : pairFiber G x Prod.mk = frameVec G L '' Metric.sphere 0 1 :=
      pairFiber_param G x Prod.mk hL
    rw [← hh]
    constructor
    · exact fun h => ⟨u.1,u.2,h,rfl⟩
    rintro ⟨v,w,hw,rfl⟩
    exact hw
  ext y
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (he u).mp hu
    obtain ⟨w,hw,rfl⟩ := (he v).mp hv
    exact ⟨(z,w),⟨hz,hw⟩,rfl⟩
  rintro ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
  exact ⟨_,_,(he _).mpr ⟨z,hz,rfl⟩,(he _).mpr ⟨w,hw,rfl⟩,rfl⟩

theorem unit_slots {P : Type*} [TopologicalSpace P] {p : P} {τ : P → ℝ} {m : P → M}
    {A B : ∀ z, TangentSpace Iₙ (m z)}
    (hτ : Continuous τ) (hm : Continuous m) (ht : ∀ z, τ z ≤ 0)
    (ha : Slot Iₙ p m A) (hb : Slot Iₙ p m B)
    (hw : 0 < weight (F.S.metric (τ p)) (m p) (A p) (B p)) :
    Slot Iₙ p m (fun z => (unitVec (F.S.metric (τ z)) (A z,B z)).1) ∧
      Slot Iₙ p m (fun z => (unitVec (F.S.metric (τ z)) (A z,B z)).2) := by
  have hc := (ip_cont F hτ hm ht ha ha).add (ip_cont F hτ hm ht hb hb)
  have hs := hc.sqrt.inv₀ (Real.sqrt_pos.mpr hw).ne'
  exact ⟨ha.smul hs,hb.smul hs⟩

end Isotropic

end Paper
end AncientKRF
end

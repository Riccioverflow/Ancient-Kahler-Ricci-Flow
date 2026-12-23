import FullKRF.PicBlockParallel
import FullKRF.PicBlockRank
import KRFRank.LocalAlternative
import KRFRank.CompactSplit

/-! # A parallel splitting from reducible curvature and positive Ricci -/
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

variable [NeZero n] [SimplyConnectedSpace M]

theorem parallel_split (hc : RiemannianMetricComplete G) (hp : ParallelNull G)
    (ha : ∀ y, NullAlgebra G y)
    (hr : ∀ y, ∀ v : TangentSpace Iₙ y, v ≠ 0 → 0 < ricciTensor G y v v)
    (hi : ¬ IrreducibleAt G x) : HasParallelSplit G := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Eₙ M
  unfold IrreducibleAt at hi
  push Not at hi
  obtain ⟨W,hw,z,hz,hne,w,hnw⟩ := hi
  obtain ⟨P,hP,he⟩ := block_of_invariant hw
  have hcom := commuting_of_positive ha hr
  obtain ⟨L,hL,hx⟩ := projection_field hp hcom hP
  have hm := hL.reflects hp hcom ha
  have h₁ : (mirror G L).reflect x z = (1:ℝ) • z := by
    rw [mirror_apply,hx,(he _).mpr hz]
    module
  have hw' : w - P w ≠ 0 := sub_ne_zero.mpr (fun h => hnw ((he w).mp h.symm))
  have h₂ : (mirror G L).reflect x (w - P w) = (-1:ℝ) • (w - P w) := by
    rw [mirror_apply,hx,map_sub,hP.idem,sub_self,smul_zero,zero_sub,neg_one_smul]
  obtain ⟨k,hk,ha'⟩ := hm.rank hc (by norm_num : (1:ℝ)*1=1) hne h₁
  obtain ⟨l,hl,hb'⟩ := hm.rank hc (by norm_num : (-1:ℝ)*(-1)=1) hw' h₂
  exact ⟨_,k,l,hm.parallel,hk,hl,ha',hb'⟩

theorem irreducible_of_no_compact_split [CompactSpace M]
    (hc : RiemannianMetricComplete G) (hp : ParallelNull G) (ha : ∀ y, NullAlgebra G y)
    (hr : ∀ y, ∀ v : TangentSpace Iₙ y, v ≠ 0 → 0 < ricciTensor G y v v)
    (hs : NoCompactSplit G) (x : M) : IrreducibleAt G x := by
  by_contra h
  obtain ⟨D,k,l,hd,hk,hl,h₁,h₂⟩ := parallel_split hc hp ha hr h
  exact D.splitting hd hk hl h₁ h₂ hs

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

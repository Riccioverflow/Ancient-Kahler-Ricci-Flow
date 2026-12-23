import FullKRF.PicComparisonTensor
import KRFRank.TransportedSlots
import FullKRF.PicAgree

/-! # Vanishing of the first covariant derivative of the comparison tensor -/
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

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open TensorNabla
variable [T2Space (TangentBundle (𝓡 n) M)]

omit [SigmaCompactSpace M] in
theorem Coherent.slots (hd : Coherent G D) (hp : ParallelNull G) :
    TransportedSlots G (fun _ _ => True) (hd.tensor hp) := by
  intro γ hγ z _
  let h₂ : ContMDiff Iᵣ Iₙ (2 : ℕ∞) γ := hγ.of_le (by decide)
  let Y (i) := parallelTransportSectionOnIcc G γ h₂ zero_lt_one (z i)
  have hy (i) (t) (ht : t ∈ Icc (0:ℝ) 1) : Stationary G γ (Y i) t :=
    ⟨parallelTransportSectionOnIcc_differentiableAt _ _ _ _ _ ht,
     parallelTransportSectionOnIcc_covDerivAlong _ _ _ _ _ ht⟩
  have he (i) : Y i 0 = z i := parallelTransportSectionOnIcc_initial _ _ _ _ _
  refine ⟨Y,funext he,hy,fun t ht => ⟨trivial,?_⟩⟩
  rcases ht.1.eq_or_lt with rfl | ht'
  · rw [funext he]
  let A := parallelTransportLinearEquivOnIcc G γ h₂ ht'
  have hm (i) : Y i t = A (z i) :=
    (stationary_endpoint hγ ht' (Y i) (fun q hq =>
      hy _ q (Icc_subset_Icc (le_refl (0:ℝ)) ht.2 hq))).trans (congrArg A (he _))
  rw [hd.value,hd.value,hm,hm,hm,hm]
  exact hd.entry hp (Transport.step hγ ht') _ _ _ _

theorem Coherent.parallel [CompactSpace M] [NeZero n] (hd : Coherent G D) (hp : ParallelNull G) :
    metricNabla0S G (hd.tensor hp) = 0 := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  apply DFunLike.ext
  intro x
  ext z
  change metricNabla0S G (hd.tensor hp) x z = 0
  have he := (hd.slots hp).derivative (x := x) (z := Fin.tail z) trivial (z 0)
  rwa [Fin.cons_self_tail] at he

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

import FullKRF.PicBarrierAlong

/-! # Trace over a frame containing the prescribed direction -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [NeZero n]

theorem Touch.hessian (h : Touch G B f u v ε K b) (hc : RiemannianMetricComplete G) (w : Tx) :
    combine (hess4 G x w) u v +
      ε * TwoPlanes.slope K b (test G B f u v) *
        (hess G B f u v w + K * horizontal G B f u v w ^ 2) ≤ 0 := by
  obtain ⟨γ,hγ,hgeo,rfl,hw⟩ := through_geodesic hc w
  change mfderiv Iᵣ Iₙ γ 0 (1:ℝ) = w at hw
  subst w
  obtain ⟨P,hp,hP⟩ := transport G hγ u.1
  obtain ⟨Q,hq,hQ⟩ := transport G hγ u.2
  obtain ⟨U,hu,hU⟩ := transport G hγ v.1
  obtain ⟨V,hv,hV⟩ := transport G hγ v.2
  have hh := Touch.along (B := B) (f := f) (ε := ε) (K := K) (b := b)
    hγ hgeo hP hQ hU hV (by rw [hp,hq,hu,hv]; exact h)
  rwa [hp,hq,hu,hv,Prod.mk.eta,Prod.mk.eta] at hh

theorem Touch.spatial (h : Touch G B f u v ε K b) (hc : RiemannianMetricComplete G)
    (hε : 0 < ε) (hK : 0 < K) {w : Tx} (hw : G.inner x w w = 1) :
    value (roughLap0SField G (metricRm04 G) x) u v +
      ε * TwoPlanes.slope K b (test G B f u v) *
        (trace G B f u v + K * horizontal G B f u v w ^ 2) ≤ 0 := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨E,i,he,rfl⟩ := through_unit hw
  have hh := linearMap_trace_eq_sum_inv_inner_apply G x E _
    (metricInverseInBasis_identity_of_orthonormal G E he)
    (leviCivitaConnection G (gradientFun G f) x).toLinearMap
  simp [identityInvMetric,diagonalInvMetric] at hh
  have hsum := Finset.sum_nonpos (s := Finset.univ) fun j _ => h.hessian hc (E j)
  simp only [hess,hessOne,combine,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum
  have hl := Finset.single_le_sum (f := fun j => horizontal G B f u v (E j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hs : 0 < ε * TwoPlanes.slope K b (test G B f u v) := by
    unfold TwoPlanes.slope boost; positivity
  rw [trace,value_real]
  simp only [readOne,LinearMap.coe_mk,AddHom.coe_mk]
  unfold roughLap0SField covDiv0SField laplacian divergence
  rw [hh]
  simp only [combine,metricTraceFirstTwoField_apply_orthonormal_basis _ E he]
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hl hK.le) _) hs.le) _) hsum

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end

import FullKRF.Paper211
import KRFRank.AffineMetric
import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Identities
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.DifferenceTimeDerivative

/-! # Stationarity of the connection on a locally symmetric ancient flow -/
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

open TwoPlanes Symmetry ConnectionDifference DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

omit [SigmaCompactSpace M] in
theorem ricci_eq_of_connection {G' : SmoothRiemannianMetric (𝓡 n) M}
    (hd : connectionDifference G' G = 0) (x : M) (v w : TangentSpace (𝓡 n) x) :
    ricciTensor G' x v w = ricciTensor G x v w := by
  have h₀ := ricciTensor_sub_eq_connectionDifference_palatini G G x v w
  have h₁ := ricciTensor_sub_eq_connectionDifference_palatini G G' x v w
  have hh : connectionDifference G' G = connectionDifference G G :=
    hd.trans (connectionDifference_self G).symm
  have h' : CovariantDerivative.difference (leviCivitaConnection G') (leviCivitaConnection G) =
      CovariantDerivative.difference (leviCivitaConnection G) (leviCivitaConnection G) := hh
  have hsec : diffSec (leviCivitaConnection G) (leviCivitaConnection G') =
      diffSec (leviCivitaConnection G) (leviCivitaConnection G) := by
    funext X Z p
    unfold diffSec
    rw [h']
  have hc : covDerivConnectionDifference G G' = covDerivConnectionDifference G G := by
    funext X Y Z p
    unfold covDerivConnectionDifference covDerivDiff
    rw [hsec,h']
  rw [hc,hh,hsec] at h₁
  rw [sub_self] at h₀
  apply sub_eq_zero.mp
  rw [h₁]
  exact h₀.symm

theorem speed_zero_of_parallel (hp : ParallelCurvature (F.S.metric t))
    (x : M) (v w : TangentSpace (𝓡 n) x) : connectionVariationSpeed F.S t x v w = 0 := by
  have hd (a b c : TangentSpace (𝓡 n) x) :
      RicciFlow.nablaRicci F.S t x (vec3 a b c) = 0 := by
    change dRic (F.S.metric t) x a b c = 0
    obtain ⟨e,he⟩ := exists_orthonormal_basis (F.S.metric t) x
    rw [dRic_frame e he]
    exact Finset.sum_eq_zero fun i _ => by rw [dRm,hp,zero_apply]
  by_contra hne
  have hpos := (F.S.metric t).pos x _ hne
  rw [connectionVariationSpeed, Geometry.Metric.inner_metricSharp, koszulRicciCovector_apply,
    hd,hd,hd] at hpos
  norm_num at hpos

theorem connection_eq_of_parallel (hp : ∀ t < (0:ℝ), ParallelCurvature (F.S.metric t))
    (ht : t < 0) (hs : s < 0) : connectionDifference (F.S.metric t) (F.S.metric s) = 0 := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  funext x
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  change connectionDifference (F.S.metric t) (F.S.metric s) x u w = 0
  by_contra hne
  let v := connectionDifference (F.S.metric t) (F.S.metric s) x u w
  let f := fun r => (F.S.metric 0).inner x
    (connectionDifference (F.S.metric r) (F.S.metric 0) x u w) v
  have hd (r : ℝ) (hr : r < 0) : HasDerivAt f 0 r := by
    have h := hasDerivWithinAt_connectionDifference_pairing F.S F.onPast
      (K := Iic 0) (fun _ hz => hz) (s := r) hr x u w v
    rw [speed_zero_of_parallel (hp r hr),map_zero,zero_apply] at h
    exact h.hasDerivAt (Iic_mem_nhds hr)
  have hts : f t = f s :=
    isOpen_Iio.is_const_of_deriv_eq_zero (isPreconnected_Iio (a := (0:ℝ)))
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r hr).deriv) ht hs
  unfold f at hts
  rw [Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_cocycle
    (F.S.metric s) (F.S.metric t),map_add,add_apply,add_eq_right] at hts
  exact ((F.S.metric 0).pos x v hne).ne' hts

end Paper
end AncientKRF
end

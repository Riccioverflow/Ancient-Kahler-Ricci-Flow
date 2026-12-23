import FullKRF.ForwardCriteria

/-! # Sharp Ricci pinching everywhere at sufficiently large scalar curvature -/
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
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.RicciFlow

namespace Forward

variable [CompactSpace M] {T : ℝ}

open Isotropic Isotropic.Deform Isotropic.Pinching
variable [SimplyConnectedSpace M] [NeZero n] (P : FlowTo (F.S.metric (-1)) T)

local notation "Iₙ" => (𝓡 n)
local notation "Idn" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
local notation "gₜ" => P.S.metric t

theorem limiting_pinching (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1))) :
    Profile.Planes (observed P) (1/n) ∧ Profile.Floors (observed P) (1/n) := by
  obtain ⟨s,hs,hs',hp⟩ := pinching P h hi
  have ha : Profile.Planes (observed P) s ∧ Profile.Floors (observed P) s := by
    apply Profile.initial
    rintro _ _ ⟨t,ht,x,A,rfl,rfl⟩
    exact A.pinched (hp t ht).1.holds (hp t ht).2
  have hd : 0 < (Fintype.card Idn : ℝ) := by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin]
    exact_mod_cast NeZero.pos n
  have hh := (criteria P h hi).endpoint hd hs
    (by rwa [Fintype.card_fin,finrank_euclideanSpace_fin]) ha.1 ha.2
  rwa [show Fintype.card Idn = n by simp] at hh

theorem high_ricci (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1))) (hs : s < 1/(n:ℝ)) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x, C ≤ metricScalarAt (P.S.metric t) x →
      ∀ v : TangentSpace Iₙ x, s * metricScalarAt (P.S.metric t) x *
        (P.S.metric t).inner x v v ≤ ricciTensor (P.S.metric t) x v v := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp
    ((criteria P h hi).eventual (limiting_pinching P h hi).2 hs)
  refine ⟨C,?_⟩
  intro t ht x hx v
  obtain ⟨A⟩ := spectral (((strict_forward P h hi ht).weak x).ricci x) (scalar_positive P h ht x)
  refine of_eigen_floor A.orth A.eigen (fun i => ?_) v
  have ha := hC _ hx A.normalized ⟨t,ht,x,A,rfl,rfl⟩ i
  exact (mul_le_mul_of_nonneg_right ha A.pos.le).trans_eq (A.eigen_value i)

end Forward

end Paper
end AncientKRF
end

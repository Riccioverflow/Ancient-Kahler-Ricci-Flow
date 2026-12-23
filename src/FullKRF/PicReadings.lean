import FullKRF.PicMinimum
import FullKRF.PicContinuity
import FullKRF.PicRange
import KRFRank.RicciRange
import FullKRF.ObcSign

/-! # Compact joint range of curvature and Ricci on orthonormal complex pairs -/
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

open Harnack.Local

def planes (G : SmoothRiemannianMetric Iₙ M) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ x, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x, Balanced G u v ∧
    (sec G u v,rho G u + rho G v,metricScalarAt G x) = p}

theorem planes_compact [CompactSpace M] (F : AncientFlow Iₙ M) (ht : t < 0) :
    IsCompact (planes (F.S.metric t)) := by
  let g := F.S.metric t
  let V := fun (_ : ℝ) (y : M) (u v : TangentSpace Iₙ y × TangentSpace Iₙ y) =>
    (bil g (starVec u) v,sec g u v,rho g u + rho g v,metricScalarAt g y)
  have hc : IsCompact (dataOver F univ t t V) := by
    apply data_compact F isCompact_univ ht
    intro p τ m A B C D _ hm _ hA hB hC hD
    have hB' : Slot Iₙ p m (fun q => -B q) := by
      simpa only [neg_one_smul] using hB.smul (continuousAt_const (y := (-1:ℝ)))
    have hb := bil_cont F (τ := fun _ => t) continuous_const hm (fun _ => ht.le) hA hB' hC hD
    have hq := sec_cont F (τ := fun _ => t) continuous_const hm (fun _ => ht.le) hA hB hC hD
    have hs : ContinuousAt (fun q => metricScalarAt g (m q)) p :=
      (scalar_regular F ht (m p)).first.self_of_nhds.continuousAt.comp hm.continuousAt
    have hr (X : ∀ q, TangentSpace Iₙ (m q)) (h : Slot Iₙ p m X) :=
      ric_cont F (τ := fun _ => t) continuous_const hm (fun _ => ht.le) h h
    exact hb.prodMk (hq.prodMk ((((hr A hA).add (hr B hB)).add
      ((hr C hC).add (hr D hD))).prodMk hs))
  have hh := (hc.inter_right (isClosed_eq continuous_fst (continuous_const (y := (0:ℂ))))).image
    continuous_snd
  convert hh using 1
  ext p
  constructor
  · rintro ⟨y,u,v,h,rfl⟩
    exact ⟨V t y u v,⟨⟨t,⟨le_rfl,le_rfl⟩,y,mem_univ _,u,v,h.first,h.second,rfl⟩,h.perp⟩,rfl⟩
  rintro ⟨_,⟨⟨s,hs,y,_,u,v,hu,hv,rfl⟩,hz⟩,rfl⟩
  have he := hs.1.antisymm hs.2
  subst s
  exact ⟨y,u,v,⟨hu,hv,hz⟩,rfl⟩

end Deform

end Isotropic

end Paper
end AncientKRF
end

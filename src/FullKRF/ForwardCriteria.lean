import FullKRF.ForwardMinimum
import FullKRF.ForwardPeak
import FullKRF.ConeEndpoint

/-! # Contact inequalities at large scalar curvature on a compact extension -/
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

def observed (r : ℝ) (V : Profile Idn) : Prop :=
  ∃ t ∈ Ico 0 T, ∃ x : M, ∃ A : Spectral (P.S.metric t) x,
    metricScalarAt (P.S.metric t) x = r ∧ A.normalized = V

theorem plane_contacts (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1)))
    (hs : 0 < s) (hf : ¬ Profile.Planes (observed P) s) (C : ℝ) :
    ∃ r U, C < r ∧ observed P r U ∧
      ∃ z w, Ortho z w ∧ U.plane s z w ≤ 0 ∧ U.speed s z w ≤ 0 := by
  have he (L : ℝ) : ∃ t ∈ Ico 0 T, ∃ x : M, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
      accepts orthoPair (P.S.metric t) u v ∧ L < upper (P.S.metric t) 1 s (-s^2) u v := by
    obtain ⟨_,_,⟨t,ht,x,A,rfl,rfl⟩,z,w,hw,hz⟩ := Profile.planes_escape hf L
    have hb := (lift_balanced A.orth z w).mpr hw
    refine ⟨_,ht,x,_,_,⟨hb.first,hb.second,hb.perp⟩,?_⟩
    rwa [neg_mul,A.plane s hw,← pinch_upper] at hz
  have hd (a b : ℝ) (z : ℂ) : orthoPair a b z ↔ a = 1 ∧ b = 1 ∧ z ∈ ({0} : Set ℂ) :=
    Iff.rfl
  obtain ⟨t,ht,x,u,v,hC,hu,hv,hmax⟩ := peak P h hi isClosed_singleton hd
    (mul_pos two_pos hs)
    (fun _ ht x _ _ ha => pinch_cap ((strict_forward P h hi ht).weak x) hs ha) he C
  obtain ⟨A⟩ := spectral (((strict_forward P h hi ht).weak x).ricci x)
    (scalar_positive P h ht x)
  obtain ⟨z,rfl⟩ := lift_onto A.orth u
  obtain ⟨w,rfl⟩ := lift_onto A.orth v
  have hw := (lift_balanced A.orth z w).mp ⟨hu.1,hu.2.1,hu.2.2⟩
  refine ⟨_,_,hC,⟨_,ht,x,A,rfl,rfl⟩,z,w,hw,?_,A.speed (hmax.2 x _ _ hu rfl)⟩
  apply le_of_mul_le_mul_right _ A.pos
  rw [A.plane s hw,zero_mul]
  rw [pinch_upper] at hv
  exact (neg_pos.mp hv).le

theorem eigen_contacts (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1)))
    (hs : 0 < s) (hf : ¬ Profile.Floors (observed P) s) (C : ℝ) :
    ∃ r U, C < r ∧ observed P r U ∧ ∃ i, U.l i ≤ s ∧ U.drift s i ≤ 0 := by
  have he (L : ℝ) : ∃ t ∈ Ico 0 T, ∃ x : M, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
      accepts unitPair (P.S.metric t) u v ∧ L < upper (P.S.metric t) 0 (-1) (2*s) u v := by
    obtain ⟨_,_,⟨t,ht,x,A,rfl,rfl⟩,i,hz⟩ := Profile.floors_escape hf (L/2)
    refine ⟨_,ht,x,_,_,A.eigen_pair i,?_⟩
    rw [A.eigen_test]
    linarith only [hz]
  have hd (a b : ℝ) (z : ℂ) : unitPair a b z ↔ a = 1 ∧ b = 1 ∧ z ∈ (univ : Set ℂ) := by
    simp [unitPair]
  obtain ⟨t,ht,x,u,v,hC,hu,hv,hmax⟩ := peak P h hi isClosed_univ hd
    (mul_pos two_pos hs)
    (fun _ ht x _ _ _ => floor_cap (((strict_forward P h hi ht).weak x).ricci x) s) he C
  obtain ⟨A⟩ := spectral (((strict_forward P h hi ht).weak x).ricci x)
    (scalar_positive P h ht x)
  obtain ⟨i,he⟩ := A.eigen_maximum hu hmax.1
  refine ⟨_,_,hC,⟨_,ht,x,A,rfl,rfl⟩,i,?_,A.drift i (hmax.2 x _ _ (A.eigen_pair i) he)⟩
  rw [← he,A.eigen_test] at hv
  exact (sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_right hv two_pos.le) A.pos.le)).le

theorem criteria (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1))) :
    Profile.Criteria (observed P) := by
  refine ⟨⟨72 * (n:ℝ)^2,by positivity,?_⟩,fun _ => plane_contacts P h hi,
    fun _ => eigen_contacts P h hi⟩
  rintro _ _ ⟨t,ht,x,A,rfl,rfl⟩
  exact A.bound ((strict_forward P h hi ht).weak x)

end Forward

end Paper
end AncientKRF
end

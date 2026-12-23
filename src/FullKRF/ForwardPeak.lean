import FullKRF.ForwardPinch
import FullKRF.ForwardAttained

/-! # Spacetime peaks of unbounded violations of a linear curvature inequality -/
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

variable {D : ℝ → ℝ → ℂ → Prop} {Z : Set ℂ} {i j k d : ℝ}

def MaxTest (G : SmoothRiemannianMetric Iₙ M) (D : ℝ → ℝ → ℂ → Prop) (i j k L : ℝ) :=
  BoundedBy D G i j k L ∧ ∀ x : M, ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
    accepts D G u v → upper G i j k u v = L → 0 ≤ source G i j k u v

theorem peak (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1)))
    (hz : IsClosed Z) (hd : ∀ a b z, D a b z ↔ a = 1 ∧ b = 1 ∧ z ∈ Z)
    (hd' : 0 < d)
    (hu : ∀ t ∈ Ico 0 T, ∀ x : M, ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
      accepts D (P.S.metric t) u v →
        upper (P.S.metric t) i j k u v ≤ d * metricScalarAt (P.S.metric t) x)
    (he : ∀ L : ℝ, ∃ t ∈ Ico 0 T, ∃ x : M, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
      accepts D (P.S.metric t) u v ∧ L < upper (P.S.metric t) i j k u v)
    (C : ℝ) :
    ∃ t ∈ Ico 0 T, ∃ x : M, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
      C < metricScalarAt (P.S.metric t) x ∧ accepts D (P.S.metric t) u v ∧
      0 < upper (P.S.metric t) i j k u v ∧
      MaxTest (P.S.metric t) D i j k (upper (P.S.metric t) i j k u v) := by
  have hc : Continuous (fun x => metricScalarAt (F.S.metric (-1)) x) :=
    F.onPast.scalarCont.comp_continuous (f := fun x => (-1,x))
      (continuous_const.prodMk continuous_id) (fun x => ⟨by show (-1:ℝ) ≤ 0; norm_num,mem_univ _⟩)
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  let B := max C (metricScalarAt (F.S.metric (-1)) p)
  have hB : 0 < B := lt_of_lt_of_le (h.compact_positive (-1) (by norm_num) p) (le_max_right _ _)
  obtain ⟨b,hb,y,z,w,hz',hw⟩ := he (d * B)
  obtain ⟨q,hq,hq'⟩ := exists_between hb.2
  rw [← slice_metric P hq' hb.1] at hz' hw
  obtain ⟨r,hr,x,u,v,ha,hv,hmax⟩ := upper_attained (F := slice P hq') (sub_neg.mpr hq)
    hz hd ⟨y,z,w,hz',hw⟩ (sub_le_sub hb.1 le_rfl)
  have ht : q+r ∈ Ico 0 T := ⟨by linarith [hr.1],by linarith [hr.2,hb.2]⟩
  have hg : (slice P hq').S.metric r = P.S.metric (q+r) := joined_right P ht.1
  have h₁ : B < metricScalarAt (P.S.metric (q+r)) x := by
    rw [hg] at ha hv
    exact lt_of_mul_lt_mul_left (hv.trans_le (hu _ ht x u v ha)) hd'.le
  have h₂ : 0-q < r := by
    refine hr.1.lt_of_ne ?_
    intro hz
    have heq : q+r = 0 := by linarith
    rw [heq,P.start] at h₁
    exact h₁.not_ge ((hp (mem_univ x)).trans (le_max_right _ _))
  refine ⟨_,ht,x,u,v,(le_max_left _ _).trans_lt h₁,?_⟩
  rw [← hg]
  refine ⟨ha,(mul_pos hd' hB).trans hv,hmax r hr,?_⟩
  intro x' u' v' h' he'
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hr' := hr.2.trans_lt (sub_neg.mpr hq)
  exact source_at_max (F := slice P hq') hr'
    ((slice_pic P h hi hq' _ hr'.le x').ricci x') h' he' h₂
    (fun s hs => hmax s ⟨hs.1,hs.2.trans hr.2⟩)

end Forward

end Paper
end AncientKRF
end

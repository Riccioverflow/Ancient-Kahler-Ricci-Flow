import KRFSphere.Curved
import KRFSphere.Immersion
import KRFDescent.Factor
import KRFDescent.Solution
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialSplitting

/-! # The complement of the split plane is a curved shrinker and embeds holomorphically -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Morse

namespace AncientKRF.Sphere
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

open Product Descent DifferentialGeometry.Geometry.Metric.Convergence.Naturality
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply

local notation "R" => 𝓘(ℝ,ℝ)

variable {d : ℕ} (S : PlaneSplit (fun _ => g) J d)

def leftJ : TangentJ 𝓘(ℝ,MorseModel d) S.N := project (project (cross S.F J))

def planeSlice : S.N → M := fun x => S.F ((x,0),0)

omit [SigmaCompactSpace M] [CompleteSpace E] [T2Space M] [FiniteDimensional ℝ E] in
theorem plane_rotates : Rotates (cross S.F J) := by
  intro x
  apply (show Function.Injective (mfderiv ((𝓘(ℝ,MorseModel d).prod R).prod R) 𝓘(ℝ,E) S.F x)
    from (S.F.mfderivToContinuousLinearEquiv (by decide) x).injective)
  exact (cross_apply S.F J x ((0,0),1)).trans (S.rotate x)

omit [SigmaCompactSpace M] [T2Space M] in
theorem plane_kahler (hk : IsKahler g J) : IsKahler (planeMetric (S.h 0)) (cross S.F J) := by
  rw [show planeMetric (S.h 0) = pullbackMetricCross g S.F from (S.iso 0).symm]
  exact kahler_cross S.F hk

omit [SigmaCompactSpace M] [T2Space M] in
theorem plane_inclusion (hk : IsKahler g J) :
    HolomorphicImmersion (S.h 0) (leftJ S) g J (planeSlice S) := by
  let I := 𝓘(ℝ,MorseModel d)
  let L := (I.prod R).prod R
  let b (x : S.N) := (x,(0:ℝ))
  let c (x : S.N × ℝ) := (x,(0:ℝ))
  have hb : ContMDiff I (I.prod R) ∞ b := contMDiff_id.prodMk contMDiff_const
  have hc : ContMDiff (I.prod R) L ∞ c := contMDiff_id.prodMk contMDiff_const
  have hd (x : S.N) (v : TangentSpace I x) :
      mfderiv I 𝓘(ℝ,E) (planeSlice S) x v = mfderiv L 𝓘(ℝ,E) S.F ((x,0),0) ((v,0),0) := by
    change mfderiv I 𝓘(ℝ,E) (S.F ∘ (c ∘ b)) x v = _
    rw [mfderiv_comp_apply x (S.F.contMDiff.mdifferentiableAt (by decide))
      ((hc.comp hb).mdifferentiableAt (by decide)), mfderiv_comp_apply x
      (hc.mdifferentiableAt (by decide)) (hb.mdifferentiableAt (by decide))]
    unfold c b
    rw [mfderiv_prod_left,mfderiv_prod_left]
    rfl
  refine ⟨S.F.contMDiff.comp (hc.comp hb),?_,?_⟩
  · intro x v w
    rw [hd,hd]
    change g.inner (S.F ((x,0),0)) _ _ = _
    rw [← pullbackMetricCross_inner,show pullbackMetricCross g S.F = planeMetric (S.h 0) from S.iso 0]
    exact plane_pair _ _ _ _
  · intro x v
    rw [hd,hd]
    have he := cross_apply S.F J ((x,0),0) ((v,0),0)
    rw [restrict_complex (plane_kahler S hk) (plane_rotates S)] at he
    exact he

theorem Curved.remove (h : Curved g J) : Curved (S.h 0) (leftJ S) := by
  have hk := plane_kahler S h.kahler
  have hr := plane_rotates S
  have hi : pullbackMetricCross g S.F = planeMetric (S.h 0) := S.iso 0
  have hR (p : (S.N × ℝ) × ℝ) : metricScalarAt g (S.F p) = metricScalarAt (S.h 0) p.1.1 := by
    rw [← metricScalar_cross g S.F,hi]
    exact plane_scalar _ _
  refine ⟨kahler_factor hk hr,?_,?_,?_,?_⟩
  · intro x
    apply bk_factor hk hr
    rw [← hi]
    exact bk_cross S.F h.kahler _ (h.bk _)
  · obtain ⟨f,hf⟩ := h.normalized
    have hu := gradientRicciSoliton_pullbackCross hf.2.1 S.F
    rw [hi] at hu
    obtain ⟨_,_,_,hv⟩ := gradientRicciSoliton_prod_real_line_potential_splitting hu zero_lt_one
    obtain ⟨_,_,_,hw⟩ := gradientRicciSoliton_prod_real_line_potential_splitting hv zero_lt_one
    obtain ⟨_,hs⟩ := gradientRicciSoliton_exists_normalized (S.complete 0) hw zero_lt_one
    rw [scaleMetric_one_eq] at hs
    exact ⟨_,hs⟩
  · obtain ⟨D,hD⟩ := h.bounded
    exact ⟨D,fun x => (hR ((x,0),0)).symm.trans_le (hD _)⟩
  · obtain ⟨x,hx⟩ := h.curved
    have he := hR (S.F.symm x)
    rw [S.F.apply_symm_apply] at he
    exact ⟨_,hx.trans_eq he⟩

end AncientKRF.Sphere
end

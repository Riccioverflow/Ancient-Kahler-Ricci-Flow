import KRFSurface.OrientChart
import KRFSurface.Chart
import KRFSphere.Curved
import DifferentialGeometry.Geometry.Metric.RicciSoliton.SurfaceShrinker
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.ConstantScalar

/-! # Holomorphic parametrization of a positive surface factor -/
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

open Surface DifferentialGeometry.Geometry.Metric.RicciSoliton

theorem Curved.riemann_sphere_at [SimplyConnectedSpace M] (hs : Curved g J)
    (hd : Module.finrank ℝ E = 2) (y : M) :
    ∃ e : OnePoint ℂ ≃ₜ M, e (0:ℂ) = y ∧ Holomorphic J (fun z : ℂ => e z) ∧
      Conformal g (fun z : ℂ => e z) ∧ PoleChart (E := E) e := by
  obtain ⟨f,hf⟩ := hs.normalized
  obtain ⟨x,hx⟩ := hs.curved
  obtain ⟨_,hR⟩ := complete_surface_shrinker_compact_constant_scalar g f zero_lt_one hd
    hf.1 hf.2.1 ⟨x,hx.ne'⟩
  obtain ⟨q,hq,hcov,_,hi,_⟩ := complete_surface_constant_scalar_round_cover g hd 1
    zero_lt_one hf.1 hR
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : ConnectedSpace TwoSphere :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere
      (show 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) by
        rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
        exact_mod_cast (by decide : 1 < (3:ℕ))) 0 zero_le_one)
  let r := hcov.diffeomorphSc hq
  obtain ⟨e,he₀,he,hpole,hg⟩ := conformal_chart_at (r.symm y)
  let u (z : ℂ) := e z
  let b := e.trans r.toHomeomorph
  suffices hb : Conformal g (fun z : ℂ => b z) by
    obtain ⟨a,ha,h⟩ := orient_chart_at hs.kahler hd b (r.contMDiff.comp he) hb
      (hpole.post r.contMDiff (fun x => (r.mfderivToContinuousLinearEquiv (by decide) x).injective))
    refine ⟨a,ha.trans ?_,h⟩
    change r (e (0:ℂ)) = y
    rw [he₀,r.apply_symm_apply]
  intro z
  obtain ⟨a,ha,ha'⟩ := hg z
  refine ⟨2/1*a,by positivity,fun v w => ?_⟩
  change g.inner (q (u z)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) (q ∘ u) z v)
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) (q ∘ u) z w) = _
  have hh := mfderiv_comp_apply z (hq.contMDiff.mdifferentiableAt (by decide) (x := u z))
    (he.mdifferentiableAt (by decide) (x := z))
  rw [hh,hh,hi,mul_assoc]
  exact congrArg ((2 / (1:ℝ)) * ·) (ha' v w)

theorem Curved.riemann_sphere [SimplyConnectedSpace M] (hs : Curved g J)
    (hd : Module.finrank ℝ E = 2) :
    ∃ e : OnePoint ℂ ≃ₜ M, Holomorphic J (fun z : ℂ => e z) ∧
      Conformal g (fun z : ℂ => e z) ∧ PoleChart (E := E) e := by
  obtain ⟨e,_,he⟩ := hs.riemann_sphere_at hd (Classical.arbitrary M)
  exact ⟨e,he⟩

end AncientKRF.Sphere
end

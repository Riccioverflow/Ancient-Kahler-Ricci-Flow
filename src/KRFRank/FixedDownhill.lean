import KRFRank.ActionTime
import KRFRank.FixedJet

/-! # Descending directions inside a fixed component -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E



open DifferentialGeometry.Analysis.ODE

variable {y : fixedComponent (action hk f t) p}

theorem RadialChart.fixed_downhill (he : RadialChart g y.val e)
    (hi : ∃ S ∈ 𝓝 (0:E), Set.InjOn e S)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f y.val = 0)
    {v : E} (hv : Weight g y.val v a) (hu : g.inner y.val v v = 1) (hn : σ*a < 0)
    (ht : Real.cos (a*t) = 1) :
    DescendingAt (fun z : fixedComponent (action hk f t) p => σ * f z.val) y := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  let A := action hk f t
  let W := fixedModel A y.val
  have ha : Preserves g A := action_isometry hk hs _
  let : LocallyPathConnectedSpace (fixedComponent A p) := locally_path_fixed hc ha p
  have hret : v ∈ W := by
    have hz := Real.sin_sq_add_cos_sq (a*t)
    rw [ht] at hz
    change (mfderiv I₁ I₁ (action hk f t) y.val v : E) = v
    rw [hv.linearization hk hs hp,ht,show Real.sin (a*t) = 0 by nlinarith,
      one_smul,zero_smul,add_zero]
  let w : W := ⟨v,hret⟩
  let F := signed σ f
  have hh : hessFun g f y.val v v = a := by
    have h := hs y.val v v
    rw [← inner_ricciSharp,hv,map_smul,smul_apply,smul_eq_mul,hu] at h
    linarith only [h]
  let L := he.liftFixed (y := y) ha
  refine paired_descent (e := L) (v := w) (F.contMDiff.continuous.comp continuous_subtype_val)
    (he.lift_center ha) (he.lift_images ha hi) (he.lift_cont ha) (he.fixed_two F W) ?_ ?_ ?_
  · change quadDeriv (fun u : W => F (e u)) 0 w < 0
    rw [he.fixed_second,signed_hess]
    change σ * hessFun g f y.val v v < 0
    rwa [hh]
  · change fderiv ℝ (fun u : W => F (e u)) 0 w = 0
    rw [he.fixed_first,signed_grad,hp,smul_zero,map_zero,zero_apply]
  intro b _
  let z := L (b • w)
  let γ (s : ℝ) : fixedComponent A p := ⟨action hk f s z.val,action_component z.property s⟩
  have hγ : Continuous γ := (Orbit.speed (rotation_complete hk f) z.val).1.continuous.subtype_mk _
  refine ⟨range γ,isPreconnected_range hγ,⟨0,Subtype.ext (curveAt_zero _ (rotation_complete hk f) z.val)⟩,
    ⟨Real.pi/a,Subtype.ext (he.half_turn hk hs hp hv (right_ne_zero_of_mul hn.ne) b)⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  exact congrArg (σ * ·) (action_potential hk f s z.val)


end AncientKRF.Soliton
end

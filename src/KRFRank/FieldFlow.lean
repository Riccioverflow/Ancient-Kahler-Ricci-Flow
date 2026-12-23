import KRFRank.VariationUnique
import KRFFields.Holomorphic

/-! # Real flows of holomorphic fields and their rotations -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Analysis.ODE

namespace AncientKRF.Sphere.Dolbeault
open TwoPlanes
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
  {X : SmoothField I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "TM" => TangentBundle I M

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem HolField.rotate (hk : IsKahler g J) (h : HolField g J X) :
    HolField g J (hk.rotate X) := by
  intro x v
  have hd (w : TangentSpace I x) :
      leviCivitaConnection g (hk.rotate X) x w = J x (leviCivitaConnection g X x w) :=
    hk.parallel X X.contMDiff x w
  rw [hd,hd,h x v]

variable [CompactSpace M]

theorem complete_field (X : SmoothField I M) : Orbit.Complete X :=
  exists_globalIntegralCurve_of_compactSupport X X.contMDiff (isClosed_tsupport _).isCompact

def fieldFlow (X : SmoothField I M) (t : ℝ) (x : M) :=
  curveAt (fun y => X y) (complete_field X) x t

theorem fieldFlow_regular (X : SmoothField I M) :
    ContMDiff (ModelWithCorners.prod Iᵣ I) I ∞ (fun z : ℝ × M => fieldFlow X z.1 z.2) :=
  contMDiff_curveAt (fun y => X y) X.contMDiff (complete_field X)

theorem fieldFlow_zero (X : SmoothField I M) : fieldFlow X 0 = id :=
  funext (curveAt_zero X (complete_field X))

theorem fieldFlow_variation (g : SmoothRiemannianMetric I M) (X : SmoothField I M) (x : M)
    (v : TangentSpace I x) : LinearVariation g X (fun s => fieldFlow X s x)
      (fun s => mfderiv I I (fieldFlow X s) x v) := by
  refine ⟨?_,covDerivAlong_mfderiv_curveAt_leviCivita g X (complete_field X) x v⟩
  exact ContMDiff.tangentMap_const_apply (fieldFlow_regular X)
    (f := fieldFlow X) x v (by simp)

theorem HolField.preserves (hk : IsKahler g J) (h : HolField g J X)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I I (fieldFlow X t) x (J x v) =
    J (fieldFlow X t x) (mfderiv I I (fieldFlow X t) x v) := by
  refine (fieldFlow_variation g X x (J x v)).unique
    ((fieldFlow_variation g X x v).rotate hk h) ?_ t
  rw [fieldFlow_zero,mfderiv_id]
  rfl

theorem fieldFlow_velocity (X : SmoothField I M) (t : ℝ) (x : M) :
    mfderiv Iᵣ I (fun s => fieldFlow X s x) t (1 : ℝ) = X (fieldFlow X t x) := by
  rw [show (fun s => fieldFlow X s x) = curveAt X (complete_field X) x from rfl,
    (curveAt_integralCurve X (complete_field X) x t).mfderiv]
  exact one_smul ℝ _

theorem fieldFlow_generator [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    (X : SmoothField I M) (t : ℝ) (x : M) :
    mfderiv I I (fieldFlow X t) x (X x) = X (fieldFlow X t x) := by
  let γ := fun s => fieldFlow X s x
  have hc : ContMDiff Iᵣ I ∞ γ :=
    (fieldFlow_regular X).comp (contMDiff_id.prodMk contMDiff_const)
  have hh : LinearVariation g X γ (fun s => X (γ s)) := by
    refine ⟨X.contMDiff.comp hc,fun s => ?_⟩
    rw [Comparison.Variation.Covariant.covDerivAlong_restrict_eq_leviCivita
      g γ X s hc (X.contMDiff.mdifferentiableAt (by decide))]
    exact congrArg (leviCivitaConnection g X (γ s)) (fieldFlow_velocity X s x)
  refine (fieldFlow_variation g X x (X x)).unique hh ?_ t
  unfold γ
  rw [fieldFlow_zero,mfderiv_id]
  rfl

theorem HolField.rotate_generator [BoundarylessManifold I M] (hk : IsKahler g J)
    (h : HolField g J X) (t : ℝ) (x : M) :
    mfderiv I I (fieldFlow (hk.rotate X) t) x (X x) = X (fieldFlow (hk.rotate X) t x) := by
  have he := (h.rotate hk).preserves hk t x (X x)
  have hh : mfderiv I I (fieldFlow (hk.rotate X) t) x (J x (X x)) =
      J (fieldFlow (hk.rotate X) t x) (X (fieldFlow (hk.rotate X) t x)) :=
    fieldFlow_generator g (hk.rotate X) t x
  have hm := congrArg (J (fieldFlow (hk.rotate X) t x)) (he.symm.trans hh)
  rwa [hk.square,hk.square,neg_inj] at hm


end AncientKRF.Sphere.Dolbeault
end

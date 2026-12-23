import KRFRank.TurnField
import KRFRank.HolRange
import DifferentialGeometry.Geometry.Metric.UnitTangentBundle

/-! # Testing tensor components on the tautological tangent vector -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

open Harnack.Local Harnack Harnack.Jets

omit [BoundarylessManifold I M] [CompleteSpace E] [I.Boundaryless] in
theorem tautological_slot (p : TangentBundle I M) :
    Slot I p (fun q : TangentBundle I M => q.proj) (fun q => q.2) := by
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I : M → Type _) p.proj
  have hx : p.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.proj
  let W (i : Fin Rk) := tangentConstInChart (I := I) p.proj (b i)
  have hW (i : Fin Rk) : ∀ᶠ y in 𝓝 p.proj, ContMDiffAt I I.tangent ∞ (T% (W i)) y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hc := tangentConstInChart_contMDiffOn_baseSet (n := ∞) (I := I) p.proj (b i)
    exact hc.contMDiffAt (e.open_baseSet.mem_nhds hy)
  choose V hV using fun i => Flat.localize (hW i)
  have hp : p ∈ e.source := e.mem_source.mpr hx
  have hc : ContinuousAt (fun q : TangentBundle I M => (e q).2) p :=
    (e.continuousAt hp).snd
  have hvr := (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt
    (x := p)
  have hv := hvr.eventually ((eventually_all.mpr hV).and (e.open_baseSet.eventually_mem hx))
  intro L hL
  have h := basis_slot V (fun q : TangentBundle I M => q.proj) hc L hL
  refine h.congr ?_
  filter_upwards [hv] with q hq
  have he : basisMap V q.proj = (e.symmL ℝ q.proj).toLinearMap := by
    apply b.ext
    intro i
    rw [show basisMap V q.proj (b i) = V i q.proj from b.constr_basis ℝ _ i]
    exact hq.1 i
  rw [he]
  have ht := e.symmL_continuousLinearMapAt (R := ℝ) hq.2 q.2
  rw [e.continuousLinearMapAt_apply_of_mem ℝ hq.2] at ht
  exact congrArg (L q) ht

variable [SigmaCompactSpace M] {F : AncientFlow I M}

omit [BoundarylessManifold I M] in
theorem hol_continuous (hk : F.Kahler J) {t : ℝ} (ht : t ≤ 0) :
    Continuous (fun p : TangentBundle I M =>
      bisec (paperRm (F.S.metric t) p.proj) (J p.proj) p.2 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  exact bisec_cont F hk (τ := fun _ => t) continuous_const
    (FiberBundle.continuous_proj E (TangentSpace I)) (fun _ => ht)
    (tautological_slot p) (tautological_slot p)


end AncientKRF.TwoPlanes
end

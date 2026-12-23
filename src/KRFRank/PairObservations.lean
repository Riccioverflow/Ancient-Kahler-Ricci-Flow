import KRFRank.PairCostContinuity
import KRFRank.UnitPairRange

/-! # Values and derivatives of a test on the slab of normalized pairs -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace TwoPlanes
open Harnack.Local
open Harnack Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {x : M} {u v : TangentSpace I x}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

variable [SigmaCompactSpace M] {F : AncientFlow I M}



abbrev PairData (ι : Type*) := ℝ × ℝ × ℝ × (ι → ℝ) × (ι → ℝ)

local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Obs" => PairData (SmoothField I M)

def observations (F : AncientFlow I M) (J : TangentJ I M) (B : TF 2) (f : Fn)
    (C r t : ℝ) (x : M) (u v : TangentSpace I x) : Obs :=
  let g := F.S.metric t
  (t, bisec (paperRm g x) (J x) u v, formAt B x u v - f x,
    fun X => pairDiff g B f x u v (X x),
    fun X => (|pairCost g B f C x u v| + 2*|t-r|)*g.inner x (X x) (X x))

theorem observations_compact [CompactSpace M] (hk : F.Kahler J) (B : TF 2) (f : Fn)
    (C r a : ℝ) {d : ℝ} (hd : d < 0) :
    IsCompact (pairRange F a d (observations F J B f C r)) := by
  apply pairRange_compact F hd
  intro p τ b U Z hτ hb ht hu hz
  have ht' (q) := (ht q).le
  have hv := bisec_cont F hk hτ hb ht' hu hz
  have hw := (form_cont B hb hu hz).sub (f.contMDiff.continuous.comp hb).continuousAt
  unfold observations
  refine ContinuousAt.prodMk hτ.continuousAt ?_
  refine ContinuousAt.prodMk hv ?_
  refine ContinuousAt.prodMk hw ?_
  refine ContinuousAt.prodMk ?_ ?_
  · exact continuousAt_pi.mpr fun X => pairDiff_cont F B f X hτ hb ht hu hz
  apply continuousAt_pi.mpr
  intro X
  have hX : Slot I p b (fun q => X (b q)) := fun _ h => h X
  have he := ip_cont F hτ hb ht' hX hX
  exact ((pairCost_cont F B f C hτ hb ht hu hz).abs.add
    (continuousAt_const.mul (hτ.continuousAt.sub continuousAt_const).abs)).mul he

end TwoPlanes
end AncientKRF
end

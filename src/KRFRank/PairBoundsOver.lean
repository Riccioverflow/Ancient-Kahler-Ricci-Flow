import KRFRank.PairRangeOver

/-! # Bounds and compactness for normalized observations over a compact subset -/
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

variable {K : Set M}
local notation "Fn" => C^∞⟮I,M;ℝ⟯

omit [BoundarylessManifold I M] in
theorem pair_form_bound_over (hK : IsCompact K) {d : ℝ} (F : AncientFlow I M) (B : TF 2) (a : ℝ) (hd : d < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a d, ∀ y ∈ K, ∀ z w,
      |formAt B y z w| ≤ C * weight (F.S.metric s) y z w := by
  have hc := pairRangeOver_compact F hK (a := a) hd (fun _ y z w => |formAt B y z w|)
    (fun _ _ _ _ _ _ hb _ hz hw => (form_cont B hb hz hw).abs)
  obtain ⟨C,hC⟩ := hc.bddAbove
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro s hs y hy z w
  by_cases hp : 0 < weight (F.S.metric s) y z w
  · have hh := hC (show _ ∈ pairRangeOver F K a d (fun _ y z w => |formAt B y z w|) from
      ⟨s,hs,y,hy,_,_,normalPair_unit hp,rfl⟩)
    dsimp only at hh
    rw [normalized_form B hp,abs_div,abs_of_pos hp] at hh
    exact (div_le_iff₀ hp).mp (hh.trans (le_max_left _ _))
  rw [weight_pos_iff,not_or,not_not,not_not] at hp
  simp [hp.1,hp.2,weight]


theorem observations_over (hK : IsCompact K) (hk : F.Kahler J) (B : TF 2) (f : Fn)
    (C r a : ℝ) {d : ℝ} (hd : d < 0) :
    IsCompact (pairRangeOver F K a d (observations F J B f C r)) := by
  apply pairRangeOver_compact F hK hd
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

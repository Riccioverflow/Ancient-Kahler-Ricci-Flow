import KRFRank.RegularComponents
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Recover joint continuity from the coordinate frame of the moving metric -/
noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.Family
open scoped Manifold ContDiff BigOperators Topology

namespace AncientKRF.TwoPlanes
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]


open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Multilinear.Coordinates
local notation "Idx" => Fin (Module.finrank ℝ E)

omit [T2Space M] [I.Boundaryless] in
theorem frame_expand (p : M) {x : M} (hx : x ∈ coordinateFrameSet (I := I) p)
    (z : E) :
    (trivializationAt E (TangentSpace I) p).symmL ℝ x z =
      ∑ i, (Module.finBasis ℝ E).repr z i • coordinateFrameAt (I := I) p i x := by
  let e := trivializationAt E (TangentSpace I) p
  let b := Module.finBasis ℝ E
  have he (i : Idx) : coordinateFrameAt (I := I) p i x = e.symmL ℝ x (b i) := by
    change e.localFrame b i x = _
    rw [e.localFrame_apply_of_mem_baseSet b hx,Bundle.Trivialization.basisAt,
      Module.Basis.map_apply,e.symmL_apply hx]
    rfl
  simpa only [map_sum,map_smul,he] using (congrArg (e.symmL ℝ x) (b.sum_repr z)).symm

omit [T2Space M] in
theorem family_of_components {s : ℕ} {K : Set ℝ}
    (A : ℝ → (x : M) → Tensor0SSpace s I x)
    (h : ∀ p : M, ∀ n : Fin s → Idx,
      ContinuousOn (fun q : ℝ × M => A q.1 q.2 (frameTuple (coordinateFrameAt (I := I) p) q.2 n))
        (K ×ˢ chartLeviCivitaGoodSet (I := I) p)) :
    tensor0SFamilyContinuousOnSet s K A := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  apply tensor0SFamilyContinuousOnSet_of_chartComp A (chartLeviCivitaGoodSet (I := I))
    (fun p => (chartLeviCivitaGoodSet_isOpen (I := I) p).mem_nhds
      (self_mem_chartLeviCivitaGoodSet (I := I) p))
  intro p z
  let c (i : Fin s) (l : Idx) := (Module.finBasis ℝ E).repr (chartModelBasis E (z i)) l
  let N := {q : K × M | q.2 ∈ chartLeviCivitaGoodSet (I := I) p}
  have he (n : Fin s → Idx) : ContinuousOn (fun q : K × M =>
      (∏ i, c i (n i)) * A q.1.val q.2 (frameTuple (coordinateFrameAt (I := I) p) q.2 n)) N := by
    apply continuousOn_const.mul
    exact (h p n).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun q hq => ⟨q.1.property,hq⟩
  apply (continuousOn_finsetSum Finset.univ (fun n _ => he n)).congr
  intro q hq
  have hx : q.2 ∈ coordinateFrameSet (I := I) p := chartLeviCivitaGoodSet_mem_baseSet hq
  simp only [frame_expand p hx]
  refine ((A q.1.val q.2).map_sum (fun i l => c i l • coordinateFrameAt (I := I) p l q.2)).trans ?_
  apply Finset.sum_congr rfl
  intro n _
  exact (A q.1.val q.2).map_smul_univ (fun i => c i (n i))
    (frameTuple (coordinateFrameAt (I := I) p) q.2 n)

theorem derivative_family {D : Analysis.TimeInterval.RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {r : ℕ} (B : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ r) (k : ℕ) :
    tensor0SFamilyContinuousOnSet (r+k) D.regular
      (fun t x => iterCov (g t) r B k x) :=
  family_of_components _ fun p n => (regular_components hg B p k n).continuousOn


end AncientKRF.TwoPlanes
end

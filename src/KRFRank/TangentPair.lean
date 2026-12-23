import KRFRank.UnitPairRange
import KRFRank.ContinuousContact

/-! # Two tangent vectors based at the same point -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


open Harnack.Local Harnack Harnack.Jets
open Topology

structure TangentPair (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  proj : M
  left : TangentSpace I proj
  right : TangentSpace I proj

namespace TangentPair
local notation "TP" => TangentPair I M

def bundles (p : TP) : TM × TM := (⟨p.proj,p.left⟩,⟨p.proj,p.right⟩)

instance : TopologicalSpace TP := TopologicalSpace.induced bundles inferInstance

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [FiniteDimensional ℝ E] in
theorem induces : IsInducing (bundles (I := I) (M := M)) := ⟨rfl⟩

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [FiniteDimensional ℝ E] in
theorem continuous_proj : Continuous (fun q : TP => q.proj) :=
  (FiberBundle.continuous_proj E (TangentSpace I)).comp induces.continuous.fst

variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {w l : ∀ q, TangentSpace I (b q)}

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem slot_bundle (hb : Continuous b) (hw : Slot I z b w) :
    ContinuousAt (fun q => (⟨b q,w q⟩ : TM)) z := by
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hb.continuousAt,?_⟩
  let e := trivializationAt E (TangentSpace I) (b z)
  have hz : b z ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (b z)
  let V (q : P) := (e (⟨b q,w q⟩ : TM)).2
  let d := Module.finBasis ℝ E
  have hc (i : Fin Rk) : ContinuousAt (fun q => d.repr (V q) i) z := by
    let L (q : P) := (d.coord i).comp (e.continuousLinearMapAt ℝ (b q)).toLinearMap
    have he (q : P) (hq : b q ∈ e.baseSet) (v : TangentSpace I (b q)) :
        L q v = d.coord i (e (⟨b q,v⟩ : TM)).2 := by
      change d.coord i (e.continuousLinearMapAt ℝ (b q) v) = _
      rw [e.continuousLinearMapAt_apply_of_mem ℝ hq]
    have ha := hb.continuousAt.eventually (e.open_baseSet.eventually_mem hz)
    have h₁ (X : VF I M) : ContinuousAt (fun q => L q (X (b q))) z := by
      have ht := (e.continuousAt (show (⟨b z,X (b z)⟩ : TM) ∈ e.source from
        e.mem_source.mpr hz)).comp (f := fun q => (⟨b q,X (b q)⟩ : TM))
          (X.contMDiff.continuous.comp hb).continuousAt
      apply ((d.coord i).continuous_of_finiteDimensional.continuousAt.comp ht.snd).congr
      filter_upwards [ha] with q hq
      exact (he q hq _).symm
    apply (hw L h₁).congr
    filter_upwards [ha] with q hq
    exact he q hq _
  have hs : ContinuousAt (fun q => ∑ i, d.repr (V q) i • d i) z :=
    tendsto_finsetSum _ fun i _ => ((hc i).smul (continuousAt_const (y := d i))).tendsto
  simpa only [d.sum_repr] using hs

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem slot_pair (hb : Continuous b) (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => (⟨b q,w q,l q⟩ : TP)) z :=
  induces.continuousAt_iff.mpr ((slot_bundle hb hw).prodMk (slot_bundle hb hl))

end TangentPair


end AncientKRF.TwoPlanes
end

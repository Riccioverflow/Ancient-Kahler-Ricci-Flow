import KRFRank.HorizontalNullPairs

/-! # Compactness of normalized pair data over compact subsets in a time slab -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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



variable {Y : Type*} [TopologicalSpace Y] {a d : ℝ}

def pairRangeOver (F : AncientFlow I M) (K : Set M) (a d : ℝ)
    (V : ℝ → (x : M) → TangentSpace I x → TangentSpace I x → Y) : Set Y :=
  {y | ∃ s ∈ Icc a d, ∃ x ∈ K, ∃ u v,
    weight (F.S.metric s) x u v = 1 ∧ V s x u v = y}

omit [BoundarylessManifold I M] in
theorem pairRangeOver_compact (F : AncientFlow I M) {K : Set M} (hK : IsCompact K) (hd : d < 0)
    (V : ℝ → (x : M) → TangentSpace I x → TangentSpace I x → Y)
    (hc : ∀ (p : (Icc a d × (K : Type _)) × E × E) (τ : (Icc a d × (K : Type _)) × E × E → ℝ)
        (b : (Icc a d × (K : Type _)) × E × E → M) (U Z : ∀ q, TangentSpace I (b q)),
      Continuous τ → Continuous b → (∀ q, τ q < 0) → Slot I p b U → Slot I p b Z →
      ContinuousAt (fun q => V (τ q) (b q) (U q) (Z q)) p) :
    IsCompact (pairRangeOver F K a d V) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := Icc a d × (K : Type _)
  let A (q : P) := pairFiber (F.S.metric q.1.val) q.2.val (V q.1.val q.2.val)
  have he : pairRangeOver F K a d V = ⋃ q, A q := by
    ext y
    constructor
    · rintro ⟨s,hs,x,hx,u,v,hw,hv⟩
      exact mem_iUnion.mpr ⟨(⟨s,hs⟩,⟨x,hx⟩),u,v,hw,hv⟩
    intro hy
    obtain ⟨⟨⟨s,hs⟩,⟨x,hx⟩⟩,u,v,hw,hv⟩ := mem_iUnion.mp hy
    exact ⟨s,hs,x,hx,u,v,hw,hv⟩
  rw [he]
  refine compact_parametric_range (isCompact_sphere (0 : E × E) 1) A ?_
  intro p
  obtain ⟨L,hL⟩ := basis_near (F.S.metric 0) p.2.val
  let X := P × E × E
  let τ (r : X) := r.1.1.val
  let b (r : X) := r.1.2.val
  let U (r : X) := basisMap L (b r) r.2.1
  let Z (r : X) := basisMap L (b r) r.2.2
  let s (r : X) := normalPair (F.S.metric (τ r)) (b r) (U r) (Z r)
  have ha : Continuous τ := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hb : Continuous b := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have ht (r : X) : τ r < 0 := lt_of_le_of_lt r.1.1.property.2 hd
  refine ⟨fun r => V (τ r) (b r) (s r • U r) (s r • Z r),?_⟩
  filter_upwards [((continuous_subtype_val.comp continuous_snd).continuousAt (x := p)).eventually hL] with q hq
  refine ⟨pairFiber_param _ _ _ (L := basisMap L q.2.val) hq,?_⟩
  intro z hz
  have hu : Slot I (q,z) b U := basis_slot L b (continuous_fst.comp continuous_snd).continuousAt
  have hv : Slot I (q,z) b Z := basis_slot L b (continuous_snd.comp continuous_snd).continuousAt
  have hn : 0 < weight (F.S.metric q.1.val) q.2.val (U (q,z)) (Z (q,z)) :=
    weight_frame_pos _ q.2.val (L := basisMap L q.2.val) hq.1 hz
  have hw := (ip_cont F ha hb (fun r => (ht r).le) hu hu).add
    (ip_cont F ha hb (fun r => (ht r).le) hv hv)
  have hs : ContinuousAt s (q,z) :=
    hw.sqrt.inv₀ (Real.sqrt_pos.mpr hn).ne'
  exact hc (q,z) τ b _ _ ha hb ht (hu.smul hs) (hv.smul hs)

end TwoPlanes
end AncientKRF
end

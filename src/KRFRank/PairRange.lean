import KRFRank.PairValues
import KRFRank.PairContinuous
import KRFRank.CompactValues

/-! # Attainment of extremal values on a closed compact parabolic slab -/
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

set_option maxHeartbeats 460000

set_option backward.isDefEq.respectTransparency false

variable [SigmaCompactSpace M] {F : AncientFlow I M}


omit [BoundarylessManifold I M] in
theorem score_cont {P : Type*} [TopologicalSpace P] {τ : P → ℝ} {b : P → M} {p : P}
    {Z W : ∀ q, TangentSpace I (b q)} (hk : F.Kahler J)
    (ha : Continuous τ) (hd : Continuous b) (ht : ∀ q, τ q ≤ 0)
    (hZ : Slot I p b Z) (hW : Slot I p b W)
    (hn : 0 < weight (F.S.metric (τ p)) (b p) (Z p) (W p)) :
    ContinuousAt (fun q => score (F.S.metric (τ q)) J (b q) (Z q) (W q)) p := by
  have hc := (ip_cont F ha hd ht hZ hZ).add (ip_cont F ha hd ht hW hW)
  exact (onPair_cont F hk ha hd ht hZ hW).div (hc.pow 2) (pow_ne_zero _ hn.ne')

omit [BoundarylessManifold I M] in
theorem pair_range {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    {τ : P → ℝ} {b : P → M} (hk : F.Kahler J)
    (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q ≤ 0) :
    IsCompact (⋃ q, pairValues (F.S.metric (τ q)) J (b q)) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  refine compact_range (isCompact_sphere (0 : E × E) 1)
    (fun q => pairValues (F.S.metric (τ q)) J (b q)) ?_
  intro p
  obtain ⟨V,hV⟩ := basis_near (F.S.metric 0) (b p)
  let X := P × E × E
  let a := fun r : X => τ r.1
  let d := fun r : X => b r.1
  let Z := fun r : X => basisMap V (d r) r.2.1
  let W := fun r : X => basisMap V (d r) r.2.2
  refine ⟨fun r => score (F.S.metric (a r)) J (d r) (Z r) (W r),?_⟩
  filter_upwards [(hb.continuousAt (x := p)).eventually hV] with q hq
  refine ⟨pairValues_param (F.S.metric (τ q)) J (b q) (L := basisMap V (b q)) hq,?_⟩
  intro z hz
  have hZ : Slot I (q,z) d Z := basis_slot V d (continuous_fst.comp continuous_snd).continuousAt
  have hW : Slot I (q,z) d W := basis_slot V d (continuous_snd.comp continuous_snd).continuousAt
  have ha : Continuous a := hτ.comp continuous_fst
  have hd : Continuous d := hb.comp continuous_fst
  have hn : 0 < weight (F.S.metric (τ q)) (b q) (Z (q,z)) (W (q,z)) :=
    weight_frame_pos (F.S.metric (τ q)) (b q) (L := basisMap V (b q)) hq.1 hz
  exact score_cont hk ha hd (fun r => ht r.1) hZ hW hn

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem bound_of_max {c : ℝ} (h : ∀ z ∈ pairValues g J x, z ≤ c)
    (y w : TangentSpace I x) :
    onPair J x y w (metricRm04 g x) ≤ c * weight g x y w ^ 2 := by
  by_cases hp : 0 < weight g x y w
  · exact (div_le_iff₀ (pow_pos hp 2)).mp (h _ (score_mem J hp))
  rw [weight_pos_iff] at hp
  push Not at hp
  obtain ⟨rfl,rfl⟩ := hp
  have he := onPair_scale J x 0 0 (metricRm04 g x) 0
  simp only [zero_smul,zero_pow (by decide : 4 ≠ 0),zero_mul] at he
  rw [he]
  simp [weight]

omit [BoundarylessManifold I M] in
theorem pair_max [CompactSpace M] (hk : F.Kahler J) {a b c : ℝ}
    (hab : a ≤ b) (ht : b ≤ 0) (hc : c ∈ pairValues (F.S.metric b) J x) :
    ∃ t ∈ Icc a b, ∃ p : M, ∃ d ≥ c, ∃ y w,
      weight (F.S.metric t) p y w = 1 ∧ onPair J p y w (metricRm04 (F.S.metric t) p) = d ∧
      ∀ s ∈ Icc a b, ∀ z : M, ∀ v u,
        onPair J z v u (metricRm04 (F.S.metric s) z) ≤ d * weight (F.S.metric s) z v u ^ 2 := by
  let P := Icc a b × M
  let A := fun p : P => pairValues (F.S.metric p.1.val) J p.2
  have ha : IsCompact (⋃ p, A p) :=
    pair_range (τ := fun p : P => p.1.val) (b := Prod.snd) hk
      (continuous_subtype_val.comp continuous_fst) continuous_snd (fun q => q.1.property.2.trans ht)
  have hmem : c ∈ ⋃ p, A p := mem_iUnion.mpr ⟨(⟨b,hab,le_rfl⟩,x),hc⟩
  obtain ⟨d,hd,hmax⟩ := ha.exists_isMaxOn ⟨c,hmem⟩ continuousOn_id
  obtain ⟨⟨⟨t,ht'⟩,p⟩,y,w,hy,hw⟩ := mem_iUnion.mp hd
  refine ⟨t,ht',p,d,hmax hmem,y,w,hy,hw,?_⟩
  intro s hs z
  exact bound_of_max fun l hl => hmax (mem_iUnion.mpr ⟨(⟨s,hs⟩,z),hl⟩)

end TwoPlanes
end AncientKRF
end

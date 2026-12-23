import KRFRank.TransportedSlots

/-! # Global maximizing lines of a positive Einstein slice -/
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


structure MaxFamily (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ) : Prop where
  kahler : IsKahler g J
  bk : ∀ y, NonnegBK (paperRm g y) (J y)
  horizontal : HorizontalSet g (maxDirections g J c)
  bound : ∀ y, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ c
  positive : 0 < c
  reaction : ∀ (y : M) (z : TangentSpace I y), MaxLine g J z c → c * ricciTensor g y z z ≤
    curvatureQuadraticCombination g (metricRm04 g) y (vec4 z (J y z) z (J y z))

omit [I.Boundaryless] in
theorem MaxFamily.line (h : MaxFamily g J c) (hu : (⟨x,u⟩ : TM) ∈ maxDirections g J c) :
    MaxLine g J u c := ⟨h.kahler,h.bk x,hu.1,hu.2,h.bound x⟩

variable [CompactSpace M] [ConnectedSpace M]

theorem MaxFamily.transport (h : MaxFamily g J c)
    {γ : ℝ → M} {U : ∀ t, TangentSpace I (γ t)} (hγ : ContMDiff Iᵣ I ∞ γ)
    (hU : ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ U t) (hu : MaxLine g J (U 0) c)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : MaxLine g J (U t) c :=
  h.line ((h.horizontal.transport_iff h.kahler hγ zero_lt_one hU t ht).mpr ⟨hu.unit,hu.value⟩)

theorem MaxFamily.exists_line (h : MaxFamily g J c) (y : M) :
    ∃ w : TangentSpace I y, MaxLine g J w c := by
  obtain ⟨⟨z,w⟩,hw,hy⟩ := h.horizontal.projects y
  change z = y at hy
  subst z
  exact ⟨w,h.line hw⟩

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M}

theorem Einstein.max_family {t : ℝ} (ht : t ≤ 0)
    (he : Einstein (F.S.metric t) l) (hl : 0 < l) (hk : F.Kahler J) (hb : F.HasBK J) :
    ∃ c, MaxFamily (F.S.metric t) J c := by
  obtain ⟨a,h,ha⟩ := he.horizontal_maximum ht hl hk hb
  have hm (y : M) (v : TangentSpace I y) (hv : (F.S.metric t).inner y v v = 1) :
      bisec (paperRm (F.S.metric t) y) (J y) v v ≤ a := ha ⟨y,v⟩ hv
  have hb' (y) := (complexBK_iff ((hk t ht).identities y)).mp (hb t ht y)
  refine ⟨a,hk t ht,hb',h,hm,?_,fun _ _ h' =>
    (he.max_conditions hl (F.complete t ht) h' hm).2⟩
  obtain ⟨⟨y,v⟩,hv⟩ := h.nonempty
  have h₀ : MaxLine (F.S.metric t) J v a := ⟨hk t ht,hb' y,hv.1,hv.2,hm y⟩
  exact (he.max_conditions hl (F.complete t ht) h₀ hm).1

end AncientKRF.TwoPlanes
end

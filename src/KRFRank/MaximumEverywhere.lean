import KRFRank.HorizontalProjection
import KRFRank.OrthogonalScalar

/-! # The maximum holomorphic sectional curvature occurs at every point -/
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


variable [CompactSpace M] [ConnectedSpace M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M}

theorem Einstein.max_at_each_point {t : ℝ} (ht : t ≤ 0)
    (he : Einstein (F.S.metric t) l) (hl : 0 < l) (hk : F.Kahler J) (hb : F.HasBK J) :
    let g := F.S.metric t
    ∃ m : ℝ, (∀ p ∈ unitVectors g, holOn g J p ≤ m) ∧
      ∀ x : M, ∃ u : TangentSpace I x, MaxLine g J u m := by
  obtain ⟨a,h,ha⟩ := he.horizontal_maximum ht hl hk hb
  refine ⟨a,ha,fun p => ?_⟩
  obtain ⟨⟨q,u⟩,hu,hq⟩ := h.projects p
  change q = p at hq
  subst p
  exact ⟨u,hk t ht,(complexBK_iff ((hk t ht).identities q)).mp (hb t ht q),
    hu.1,hu.2,fun w hw => ha ⟨q,w⟩ hw⟩

theorem Einstein.hol_constant_of_point {t : ℝ} (ht : t ≤ 0)
    (he : Einstein (F.S.metric t) l) (hl : 0 < l) (hk : F.Kahler J) (hb : F.HasBK J)
    {p : M} (hp : OrthogonalPositiveAt (F.S.metric t) J p) :
    ConstantHol (F.S.metric t) J (4*l/((Rk:ℝ)+2)) := by
  obtain ⟨a,ha,h⟩ := he.max_at_each_point ht hl hk hb
  obtain ⟨u,hu⟩ := h p
  have hm (y : M) (v : TangentSpace I y) (hv : (F.S.metric t).inner y v v = 1) :
      bisec (paperRm (F.S.metric t) y) (J y) v v ≤ a := ha ⟨y,v⟩ hv
  have h₀ (w) (ho : (F.S.metric t).inner p u w = 0)
      (hj : (F.S.metric t).inner p (J p u) w = 0)
      (hw : bisec (paperRm (F.S.metric t) p) (J p) u w = 0) : w = 0 := by
    by_contra hn
    obtain ⟨r,_,hr⟩ := unit_scale hn (F.S.metric t)
    have hh := hp u _ hu.unit hr (by simp [ho]) (by simp [hj])
    have k := hu.kahler.identities p
    rw [k.b_symm,k.bisec_smul (paperRm_smul _ _),k.b_symm w u,hw,mul_zero] at hh
    exact lt_irrefl _ hh
  obtain ⟨ht',hc⟩ := he.hol_rigid_of_one_line hl (F.complete _ ht) hu hm h₀
  rwa [← ht',mul_div_cancel_right₀ _ (by positivity : (Rk:ℝ)+2 ≠ 0)]


end AncientKRF.TwoPlanes
end

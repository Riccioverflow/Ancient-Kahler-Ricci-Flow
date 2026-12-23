import KRFRank.MaximalAction

/-! # Transverse Jacobi operators and null rows at a maximal line -/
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


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

namespace MaxFamily
variable (h : MaxFamily g J c) (hu : MaxLine g J u c)
include h hu

theorem transverse_pair (hv : g.inner x v v = 1) (ho : g.inner x u v = 0)
    (hi : g.inner x (j u) v = 0) (w : TangentSpace I x) :
    T u v u w = T u (j v) u (j w) :=
  (hu.transverse_structure h.positive (h.reaction x u hu) hv ho hi).1 w

theorem transverse_operator (hv : g.inner x v v = 1) (ho : g.inner x u v = 0)
    (hi : g.inner x (j u) v = 0) :
    K u (j v) u = j (K u v u) := by
  apply inner_ext g
  intro w
  have hw := h.transverse_pair hu hv ho hi (j w)
  rw [h.kahler.square,(h.kahler.identities x).neg₄] at hw
  have hk := h.kahler.orthogonal x (j w) (K u v u)
  rw [h.kahler.square,map_neg,neg_apply,inner_operator] at hk
  rw [inner_operator]
  linarith only [hk,hw]

omit h in
theorem null_row (hv : bisec T (j) u v = 0) (w : TangentSpace I x) :
    T u (j u) v (j w) = 0 := by
  have k := hu.kahler.identities x
  have he := k.bisec_cauchy (paperRm_smul g x) hu.bk v w u
  rw [k.pair v (j w),k.b_symm v u,hv,zero_mul] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

theorem null_transverse (hv : bisec T (j) u v = 0) :
    g.inner x u v = 0 ∧ g.inner x (j u) v = 0 := by
  have k := hu.kahler.identities x
  let L := k.bisectionRow (paperRm_smul g x) u
  have hh (y : TangentSpace I x) : L y v = 0 :=
    (k.bisectionRow_symm (paperRm_smul g x) u y v).trans (null_row hu hv y)
  exact ⟨(mul_eq_zero.mp ((hu.mixed v).symm.trans (hh u))).resolve_left h.positive.ne',
    (mul_eq_zero.mp ((hu.mixed_J v).symm.trans (hh (j u)))).resolve_left h.positive.ne'⟩

theorem null_section (hv : bisec T (j) u v = 0) (w : TangentSpace I x) :
    T u v u w = 0 := by
  by_cases hn : v = 0
  · subst v
    have h₀ := (hu.kahler.identities x).add₂ u 0 0 u w
    rw [zero_add] at h₀
    linarith only [h₀]
  obtain ⟨r,hr,he⟩ := unit_scale hn g
  obtain ⟨ho,hi⟩ := h.null_transverse hu hv
  have hs := h.transverse_pair hu he (by simp [ho]) (by simp [hi]) w
  have k := hu.kahler.identities x
  rw [map_smul,k.smul_second (paperRm_smul g x),k.smul_second (paperRm_smul g x)] at hs
  have hh := mul_left_cancel₀ hr.ne' hs
  have heq := k.bisectionRow_split (paperRm_smul g x) u v w
  have hz : k.bisectionRow (paperRm_smul g x) u v w = 0 := null_row hu hv w
  linarith only [hh,heq,hz]

end MaxFamily

end AncientKRF.TwoPlanes
end

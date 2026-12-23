import KRFRank.BisectionReaction
import KRFRank.NullReaction
import KRFRank.MixedVanish

/-! # Every zero bisectional pair annihilates the mixed curvature at an interior time -/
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

local notation "T" => paperRm g x
local notation "j" => J x

omit [BoundarylessManifold I M] in
theorem null_pair_algebra (hk : IsKahler g J) (hb : NonnegBK T (j))
    (hn : bisec T (j) u v = 0)
    (hr : curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (j u) v (j v)) ≤ 0) :
    ∀ a b, T a b u v = 0 ∧ T a b u (j v) = 0 := by
  obtain ⟨f,hf⟩ := exists_orthonormal_basis g x
  let h := hk.identities x
  let hs := paperRm_smul g x
  have he := bisection_reaction hk hf u v
  have ht := h.null_trace hs f u v hb hn
  apply h.line_zero
  apply h.line_zero_of_sum hs f
  exact (le_add_of_nonneg_left ht).trans (he.ge.trans
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr))

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
    {F : AncientFlow I M} {t : ℝ}

theorem null_pair (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0) :
    bisec (paperRm (F.S.metric t) x) (j) u v = 0 ↔
    ∀ a b, paperRm (F.S.metric t) x a b u v = 0 ∧ paperRm (F.S.metric t) x a b u (j v) = 0 := by
  have h := (hk t ht.le).identities x
  constructor
  · intro hn
    exact null_pair_algebra (hk t ht.le) ((complexBK_iff h).mp (hb t ht.le x)) hn
      (null_reaction hk hb ht hn)
  intro he
  rw [h.b_sectional,(he u v).1,(he u (j v)).2,add_zero]

theorem null_pair_equality (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (hn : bisec (paperRm (F.S.metric t) x) (j) u v = 0) :
    let g := F.S.metric t
    curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (j u) v (j v)) = 0 := by
  obtain ⟨f,hf⟩ := exists_orthonormal_basis (F.S.metric t) x
  have h := (hk t ht.le).identities x
  have he := bisection_reaction (hk t ht.le) hf u v
  have hn' := (complexBK_iff h).mp (hb t ht.le x)
  have ha := h.null_trace (paperRm_smul (F.S.metric t) x) f u v hn' hn
  refine le_antisymm (null_reaction hk hb ht hn) ?_
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  rw [he]
  exact add_nonneg ha (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end AncientKRF.TwoPlanes
end

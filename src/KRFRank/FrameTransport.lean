import KRFRank.NullTransport
import KRFRank.SectionPencil

/-! # The whole splitting frame is transported along a smooth arc -/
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
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}


def lines (J : TangentJ I M) (x : M) (u v : TangentSpace I x) : Fin 4 → TangentSpace I x :=
  ![u,J x u,v,J x v]

omit [CompleteSpace E] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem Adapted.lines_eq {e : Fin 4 → TangentSpace I x} (he : Adapted g J x e) :
    lines J x (e 0) (e 2) = e := by
  funext i
  fin_cases i
  · rfl
  · exact he.first.symm
  · rfl
  exact he.second.symm

theorem ProductSlice.of_sections (h : ProductSlice g J)
    (he : Adapted g J x (lines J x u v)) (hz : paperRm g x u v u v = 0)
    (hi : paperRm g x u (J x v) u (J x v) = 0) :
    ProductAt g J x (lines J x u v) := by
  obtain ⟨e,hf,_⟩ := h.split x
  have k := h.kahler.identities x
  have hm := k.pencil_minor (paperRm_smul g x) (hf.sectional_nonneg h.kahler (h.bk x)) u v
  apply product_of_frame h.kahler (h.bk x) h.dim he
  change Sphere.Ray.RealNull (paperRm g x) (J x) u v
  refine ⟨by rw [k.b_sectional,hz,hi,add_zero],hz,?_⟩
  unfold minor at hm
  rw [hz,zero_mul] at hm
  nlinarith only [hm]

variable {a b : ℝ} {U V : ∀ s, TangentSpace I (γ s)}

omit [CompleteSpace E] [BoundarylessManifold I M] [T2Space M] in
theorem Stationary.inner_const (hγ : ContMDiff Iᵣ I ∞ γ)
    (hU : ∀ t ∈ Icc a b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc a b, Stationary g γ V t) (t : ℝ) (ht : t ∈ Icc a b) :
    g.inner (γ t) (U t) (V t) = g.inner (γ a) (U a) (V a) :=
  Construction.parallel_transport_preserves_inner_product g γ (N := 2) le_rfl
    (hγ.of_le (by decide)) U V (fun r h => (hU r h).1) (fun r h => (hV r h).1)
    (fun r h => (hU r h).2) (fun r h => (hV r h).2) t ht

theorem ProductSlice.frame_transport (h : ProductSlice g J) (hγ : ContMDiff Iᵣ I ∞ γ)
    (hU : ∀ t ∈ Icc a b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc a b, Stationary g γ V t)
    (hJ : ∀ t ∈ Icc a b, Stationary g γ (fun r => J (γ r) (V r)) t)
    (he : ProductAt g J (γ a) (lines J (γ a) (U a) (V a))) :
    ∀ t ∈ Icc a b, ProductAt g J (γ t) (lines J (γ t) (U t) (V t)) := by
  intro t ht
  apply h.of_sections
  · apply adapted h.kahler
    · rw [Stationary.inner_const hγ hU hU t ht]
      exact he.orth 0 0
    · rw [Stationary.inner_const hγ hV hV t ht]
      exact he.orth 2 2
    · rw [Stationary.inner_const hγ hU hV t ht]
      exact he.orth 0 2
    · exact (Stationary.inner_const hγ hU hJ t ht).trans (he.orth 0 3)
  · refine h.null_transport hγ hU hV ?_ t ht
    let e := lines J (γ a) (U a) (V a)
    change paperRm g (γ a) (e 0) (e 2) (e 0) (e 2) = 0
    have hh : ProductAt g J (γ a) e := he
    rw [hh.formula]
    norm_num [area,hh.orth]
  refine h.null_transport hγ hU hJ ?_ t ht
  let e := lines J (γ a) (U a) (V a)
  change paperRm g (γ a) (e 0) (e 3) (e 0) (e 3) = 0
  have hh : ProductAt g J (γ a) e := he
  rw [hh.formula]
  norm_num [area,hh.orth]

end AncientKRF.TwoPlanes
end

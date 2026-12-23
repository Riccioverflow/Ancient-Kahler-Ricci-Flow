import KRFRank.TransverseOperator

/-! # A spanning test for linear functionals at a maximizing line -/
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

theorem linear_test (f : TangentSpace I x →ₗ[ℝ] ℝ) (h₁ : f u = 0) (h₂ : f (j u) = 0)
    (ht : ∀ v, g.inner x v v = 1 → g.inner x u v = 0 → g.inner x (j u) v = 0 →
      f (K u v u) = 0)
    (hn : ∀ v, bisec T (j) u v = 0 → f v = 0)
    (w : TangentSpace I x) : f w = 0 := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  obtain ⟨y,hy,_⟩ := orth_represent he f
  by_cases hz : y = 0
  · simp [hy,hz]
  obtain ⟨r,_,hv⟩ := unit_scale hz g
  let v := r • y
  have ho : g.inner x u v = 0 := by
    rw [g.symm,show v = r • y from rfl,map_smul,smul_apply,smul_eq_mul,← hy,h₁,mul_zero]
  have hi : g.inner x (j u) v = 0 := by
    rw [g.symm,show v = r • y from rfl,map_smul,smul_apply,smul_eq_mul,← hy,h₂,mul_zero]
  have hk (t : TangentSpace I x) : g.inner x v t = r * f t := by
    simp [v,hy]
  have hs : T u v u v = 0 := by
    have hh := hk (K u v u)
    rw [inner_operator,ht v hv ho hi,mul_zero] at hh
    exact neg_eq_zero.mp hh
  have hn' : bisec T (j) u v = 0 := by
    rw [(h.kahler.identities x).b_sectional,← h.transverse_pair hu hv ho hi,hs,zero_add]
  have hh := hk v
  rw [hn v hn',mul_zero] at hh
  exact (one_ne_zero (hv.symm.trans hh)).elim

end MaxFamily

end AncientKRF.TwoPlanes
end

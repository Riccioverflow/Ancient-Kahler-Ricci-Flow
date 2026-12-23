import KRFRank.MapAlong
import KRFRank.HamHessian

/-! # The second fundamental form of a holomorphic map is complex bilinear -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E




open Rectangles
open Connection.ParallelTransport.AlongCurve
open Connection.ParallelTransport.Derivative
open Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Parallel
variable {i : M → M} {c : ℝ → M} {u v : TangentSpace 𝓘(ℝ,E) x}
local notation "Vx" => (TangentSpace I₁ : M → Type _)
local notation "Dc" => fun t : ℝ => mfderiv Iᵣ I₁ c t (1:ℝ)


variable [T2Space M]

def ComplexMap (J : TangentJ I₁ M) (i : M → M) : Prop :=
  ∀ y v, mfderiv I₁ I₁ i y (J y v) = J (i y) (mfderiv I₁ I₁ i y v)

theorem map_defect_J (hk : IsKahler g J) (hi : ContMDiff I₁ I₁ ∞ i) (hh : ComplexMap J i)
    (x : M) (u v : Vx x) :
    secondFundamentalFormAmbientAt g g i x u (J x v) =
      J (i x) (secondFundamentalFormAmbientAt g g i x u v) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  obtain ⟨Y,rfl,_⟩ := exists_section_with_value_and_covariantDerivative_zero (leviCivitaConnection g) x v
  obtain ⟨c,hc,_,hu⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (I := I₁) BoundarylessManifold.isInteriorPoint u (univ_mem : univ ∈ 𝓝 x)
  let V := fun s => Y (c s)
  have hv : ContMDiff Iᵣ (I₁).tangent ∞ (fun s => (⟨c s,V s⟩ : TangentBundle I₁ M)) :=
    Y.contMDiff.comp hc
  obtain ⟨hw,hj⟩ := Cover.rotate_along hk V 0 (hv 0)
  have ha := map_along g hi hc V 0 (hv 0)
  have hb := map_along g hi hc (fun s => J (c s) (V s)) 0 hw
  have hp := (Cover.rotate_along hk (c := i ∘ c)
    (fun s => mfderiv I₁ I₁ i (c s) (V s)) 0
    (((hi.contMDiff_tangentMap (m := ∞) (by simp)).comp hv) 0)).2
  change covDerivAlong g (i ∘ c) (fun s => J (i (c s)) (mfderiv I₁ I₁ i (c s) (V s))) 0 =
    J (i (c 0)) (covDerivAlong g (i ∘ c) (fun s => mfderiv I₁ I₁ i (c s) (V s)) 0) at hp
  simp_rw [← hh _ _] at hp
  erw [hb,ha,hj,hh,map_add] at hp
  have he := add_left_cancel hp
  exact (congrArg (fun q : TangentBundle I₁ M =>
    secondFundamentalFormAmbientAt g g i q.1 q.2 (J q.1 (Y q.1))) hu).symm.trans
      (he.trans (congrArg (fun q : TangentBundle I₁ M =>
        J (i q.1) (secondFundamentalFormAmbientAt g g i q.1 q.2 (Y q.1))) hu))

theorem map_defect_pair (hk : IsKahler g J) (hi : ContMDiff I₁ I₁ ∞ i) (hh : ComplexMap J i)
    (x : M) (v : Vx x) :
    secondFundamentalFormAmbientAt g g i x (J x v) (J x v) =
      -secondFundamentalFormAmbientAt g g i x v v := by
  rw [map_defect_J hk hi hh,secondFundamentalFormAmbientAt_symmetric g g
    ((hi x).of_le (by decide)),map_defect_J hk hi hh,hk.square]


end AncientKRF.Soliton
end

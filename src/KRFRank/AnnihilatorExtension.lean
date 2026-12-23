import KRFRank.NullRadial
import KRFRank.FrameOperator
import KRFRank.PairAlgebra

/-! # Extend an annihilating form while keeping it zero on all null bisections -/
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


variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction


variable [CompactSpace M] [T2Space (TangentBundle I M)]

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.extend_annihilator (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) {L : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hl : ∀ u v, bisec (paperRm g x) (J x) u v = 0 → g.inner x v (L u) = 0) :
    ∃ B : B₂, (∀ u v, B x (vec2 u v) = g.inner x v (L u)) ∧
      ∀ y : M, ∀ z w, bisec (paperRm g y) (J y) z w = 0 → B y (vec2 z w) = 0 := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  obtain ⟨X,Y,hx,hy,hn⟩ := h.extend_frame hk x e L
  let Q := frameOperator g X Y
  have ha (w) : Q x w = L w :=
    frameOperator_action (E := E) (g := g) (x := x) (y := x) (X := X) (Y := Y) he (LinearEquiv.refl ℝ (TangentSpace I x)) L (fun _ _ => rfl) hx hy w
  let S := {y : M | ∀ z w, bisec (paperRm g y) (J y) z w = 0 → g.inner y (Q y z) w = 0}
  have hs : S ∈ 𝓝 x := by
    filter_upwards [hn] with y h₁
    obtain ⟨A,hA,hX,hY⟩ := h₁
    intro z w hb
    obtain ⟨u,rfl⟩ := A.surjective z
    obtain ⟨v,rfl⟩ := A.surjective w
    have he' : Q y (A u) = A (L u) := frameOperator_action (E := E) (g := g) (x := x) (y := y) (X := X) (Y := Y) he A L hA.inner hX hY u
    rw [he',hA.inner,g.symm]
    exact hl u v ((hA.null u v).mp hb)
  obtain ⟨χ,hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) (c := x) hs).ex_mem
  let R (y : M) := χ y • Q y
  have hR (U V : SmoothField I M) : ContMDiff I Iᵣ ∞ (fun y => g.inner y (R y (U y)) (V y)) := by
    simp only [R,smul_apply,map_smul,smul_eq_mul]
    exact χ.contMDiff.mul (frameOperator_smooth g X Y U V)
  refine ⟨actionField g R hR,?_,?_⟩
  · intro u v
    rw [actionField_value]
    simp only [R,χ.eq_one,one_smul,ha,g.symm x (L u)]
  intro y z w hb
  rw [actionField_value]
  by_cases h₁ : χ y = 0
  · simp [R,h₁]
  have h₂ : y ∈ S := hχ (subset_closure (show y ∈ Function.support (χ : M → ℝ) from h₁))
  simp only [R,smul_apply,map_smul,smul_eq_mul,h₂ z w hb,mul_zero]


end AncientKRF.TwoPlanes
end

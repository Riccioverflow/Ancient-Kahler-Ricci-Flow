import KRFRank.NullIsometry
import KRFRank.PairAlgebra

/-! # Invariance of the annihilator and its normalizer -/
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


open Holonomy
local notation "Vx" => TangentSpace I x
local notation "Vy" => TangentSpace I y
variable {A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y}
    {C : TangentSpace I x →L[ℝ] TangentSpace I x}
    {D : TangentSpace I y →L[ℝ] TangentSpace I y}

omit [BoundarylessManifold I M] [T2Space M] [I.Boundaryless]

theorem NullIsometry.reverse (h : NullIsometry g J A) :
    NullIsometry g J (x := y) (y := x) A.symm := by
  refine ⟨fun u v => ?_,fun u => ?_,fun u v => ?_⟩
  · simpa only [A.apply_symm_apply] using (h.inner (A.symm u) (A.symm v)).symm
  · apply A.injective
    rw [A.apply_symm_apply,h.complex,A.apply_symm_apply]
  simpa only [A.apply_symm_apply] using (h.null (A.symm u) (A.symm v)).symm

theorem NullIsometry.annihilator (h : NullIsometry g J A)
    (he : ∀ w, D (A w) = A (C w)) (hd : D ∈ pairAnnihilator g J y) :
    C ∈ pairAnnihilator g J x := by
  constructor
  · intro z
    apply A.injective
    rw [← he,h.complex,hd.1,he,h.complex]
  intro u v hn
  have hv := hd.2 _ _ ((h.null u v).mpr hn)
  rwa [he,h.inner] at hv

def carry (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y)
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) : TangentSpace I y →L[ℝ] TangentSpace I y :=
  (A.toLinearMap.comp (C.toLinearMap.comp A.symm.toLinearMap)).toContinuousLinearMap

theorem NullIsometry.algebra (h : NullIsometry g J A)
    (he : ∀ w, D (A w) = A (C w)) (hd : D ∈ pairAlgebra g J y) :
    C ∈ pairAlgebra g J x := by
  refine ⟨h.annihilator he hd.1,?_⟩
  intro L hL
  let H := carry A L
  have hq (w : Vy) : L (A.symm w) = A.symm (H w) := by
    change L (A.symm w) = A.symm (A (L (A.symm w)))
    rw [A.symm_apply_apply]
  have hh := h.reverse.annihilator hq hL
  have hv (z : Vx) : H (A z) = A (L z) := by
    change A (L (A.symm (A z))) = _
    rw [A.symm_apply_apply]
  refine h.annihilator (D := D*H-H*D) ?_ (hd.2 H hh)
  intro w
  change D (H (A w)) - H (D (A w)) = A (C (L w) - L (C w))
  rw [hv,he,he,hv,map_sub]

theorem NullIsometry.pullback (h : NullIsometry g J A) (hd : D ∈ pairAlgebra g J y) :
    carry A.symm D ∈ pairAlgebra g J x := by
  refine h.algebra ?_ hd
  intro w
  change D (A w) = A (A.symm (D (A w)))
  rw [A.apply_symm_apply]


end AncientKRF.TwoPlanes
end

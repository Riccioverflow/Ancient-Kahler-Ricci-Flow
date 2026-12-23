import KRFRank.PeakKernel

/-! # Tuples of tangent vectors with a common base point -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}



open Topology

structure FramePoint (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (ι : Type) where
  base : M
  vec : ι → TangentSpace (𝓡 n) base

namespace FramePoint
variable {ι : Type}
local notation "FP" => FramePoint n M ι

def record (w : FP) : M × (ι → TM) := (w.base,fun i => ⟨w.base,w.vec i⟩)

instance : TopologicalSpace FP := TopologicalSpace.induced record inferInstance

omit [T2Space M] in
theorem inducing : IsInducing (record (n := n) (M := M) (ι := ι)) := ⟨rfl⟩

theorem range_closed : IsClosed (range (record (n := n) (M := M) (ι := ι))) := by
  have he : range (record (n := n) (M := M) (ι := ι)) =
      ⋂ i : ι, {z : M × (ι → TM) | z.1 = (z.2 i).proj} := by
    ext z
    rw [mem_iInter]
    constructor
    · rintro ⟨w,rfl⟩ i
      rfl
    intro hz
    refine ⟨⟨z.1,fun i => (z.2 i).2⟩,Prod.ext rfl (funext fun i => ?_)⟩
    exact congrArg (fun b => (⟨b,(z.2 i).2⟩ : TM)) (show z.1 = (z.2 i).proj from hz i)
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq continuous_fst
    ((FiberBundle.continuous_proj Eu (TangentSpace I₁)).comp
      ((continuous_apply i).comp continuous_snd))

omit [T2Space M] in
theorem base_cont : Continuous (fun w : FP => w.base) := inducing.continuous.fst

omit [T2Space M] in
theorem vec_cont (i : ι) : Continuous (fun w : FP => (⟨w.base,w.vec i⟩ : TM)) :=
  (continuous_apply i).comp inducing.continuous.snd

omit [T2Space M] in
theorem pair_cont (i j : ι) : Continuous (fun w : FP =>
    (⟨w.base,w.vec i,w.vec j⟩ : TangentPair I₁ M)) :=
  TangentPair.induces.continuous_iff.mpr ((vec_cont i).prodMk (vec_cont j))

end FramePoint

end Soliton
end AncientKRF
end

import FullKRF.PicComparisonChart
import DifferentialGeometry.Geometry.Bundle.Section

/-! # Continuous observations on the orthonormal frame bundle -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

open Simons Simons.Reaction
open scoped RealInnerProductSpace
variable {P₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x} {c : ℝ}
local notation "e₀" => stdOrthonormalBasis ℝ Eₙ
local notation "soV" => generators (innerₗ Eₙ)
local notation "Curv" => Rigidity.Operator Eₙ

open Harnack.Local
local notation "Frames" => (Fin rnk → Eₙ)
local notation "Idx" => Fin rnk
variable {Y : Type*} [TopologicalSpace Y]

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open TensorNabla TensorNorm
local notation "B₄" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 4
local notation "InChart" => (M × Frames)

def Observable (f : ∀ x : M, (Idx → TangentSpace Iₙ x) → Y) : Prop :=
  ∀ X : Idx → SmoothField Iₙ M,
    Continuous (fun w : InChart => f w.1 (fun i => extendFrame X w.1 (w.2 i)))

omit [SigmaCompactSpace M] [T2Space M] in
theorem continuous_frame (X : Idx → SmoothField Iₙ M) (j : Idx) :
    Continuous (fun z : InChart =>
      (⟨z.1,extendFrame X z.1 (z.2 j)⟩ : TangentBundle Iₙ M)) := by
  let U := fun i (z : M × Eₙ) => ⟪e₀ i,z.2⟫ • X i z.1
  have h : ContMDiff ((Iₙ).prod Iₙ) (Iₙ).tangent ∞
      (fun z : M × Eₙ => (⟨z.1,extendFrame X z.1 z.2⟩ : TangentBundle Iₙ M)) := by
    have hb : ContMDiff ((Iₙ).prod Iₙ) Iₙ ∞ (fun z : M × Eₙ => z.1) := contMDiff_fst
    apply hb.sum_bundle (F := Eₙ) (V := (TangentSpace Iₙ : M → Type _)) (u := U) Finset.univ
    intro i _
    have hf : ContMDiff ((Iₙ).prod Iₙ) 𝓘(ℝ) ∞ (fun z : M × Eₙ => ⟪e₀ i,z.2⟫) :=
      (innerSL ℝ (e₀ i)).contDiff.contMDiff.comp contMDiff_snd
    exact hf.smul_bundle (F := Eₙ) (V := (TangentSpace Iₙ : M → Type _))
      (b := fun z : M × Eₙ => z.1) (s := fun z => X i z.1) ((X i).contMDiff.comp hb)
  exact h.continuous.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))

omit [SigmaCompactSpace M] [T2Space M] in
theorem observable_tensor {k : ℕ}
    (B : Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) k) (i : Fin k → Idx) :
    Observable (n := n) (M := M) (fun x v => B x (fun a => v (i a))) := by
  intro X
  exact continuous_section_apply_base (𝕜 := ℝ) (I := Iₙ) (M := M) (P := InChart) (n := k)
    Prod.fst continuous_fst (fun q => B q.1) (B.contMDiff.continuous.comp continuous_fst)
    (fun a q => extendFrame X q.1 (q.2 (i a))) (fun a => continuous_frame X (i a))

omit [SigmaCompactSpace M] in
theorem Observable.compact [CompactSpace M] (hp : ParallelNull G)
    {f : ∀ x : M, (Idx → TangentSpace Iₙ x) → Y} (hf : Observable (n := n) f) :
    IsCompact {z | ∃ x : M, ∃ P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x,
      IsFrame G (x := x) P ∧ z = f x (fun i => P (e₀ i))} := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Eₙ M
  simp only [ofPred_exists]
  refine compact_parametric_range (compact_unitFrames n) _ ?_
  intro x
  obtain ⟨s,hx,ho,_,X,hX⟩ := moving_frame hp x
  refine ⟨fun w => f w.1 (fun i => extendFrame X w.1 (w.2 i)),?_⟩
  filter_upwards [ho.mem_nhds hx] with q hq
  refine ⟨?_,fun _ _ => (hf X).continuousAt⟩
  simpa only [ofPred_exists] using parametrization (G := G) (x := q) (X := X) (hX.orth q hq) (f q)

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end

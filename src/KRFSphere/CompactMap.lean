import KRFSphere.Levi
import KRFSphere.TraceZero
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Holomorphic maps from compact Kähler manifolds to a strictly psh target -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.DifferentialForm (exteriorDerivative pullback exteriorDerivative_pullback pullback_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF.Sphere
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
local notation "N" => Module.finrank ℝ E


variable [I.Boundaryless] [SigmaCompactSpace M] [CompactSpace M]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]
  [T2Space Y] {q : SmoothRiemannianMetric 𝓘(ℝ,D) Y} {B : TangentJ 𝓘(ℝ,D) Y}
  {ρ : Y → ℝ} {f : M → Y}

theorem StrictPSH.derivative_zero (hρ : StrictPSH q B ρ) (hb : IsKahler q B)
    (hk : IsKahler g J) (hf : ContMDiff I 𝓘(ℝ,D) ∞ f)
    (hj : ∀ x v, mfderiv I 𝓘(ℝ,D) f x (J x v) = B (f x) (mfderiv I 𝓘(ℝ,D) f x v))
    (x : M) : mfderiv I 𝓘(ℝ,D) f x = 0 := by
  obtain ⟨α,hα⟩ := levi_primitive hb hρ.smooth
  let β := pullback f hf α
  have he (y : M) (v : TangentSpace I y) : exteriorDerivative β y ![v,J y v] =
      levi q B ρ (f y) (mfderiv I 𝓘(ℝ,D) f y v) (mfderiv I 𝓘(ℝ,D) f y v) := by
    unfold β
    rw [← exteriorDerivative_pullback,pullback_apply]
    change exteriorDerivative α (f y) (fun i => mfderiv I 𝓘(ℝ,D) f y (![v,J y v] i)) = _
    rw [show (fun i => mfderiv I 𝓘(ℝ,D) f y (![v,J y v] i)) =
      ![mfderiv I 𝓘(ℝ,D) f y v,mfderiv I 𝓘(ℝ,D) f y (J y v)] by funext i; fin_cases i <;> rfl]
    rw [hα,hj,levi_apply,levi_apply,hb.square,map_neg,map_neg,LinearMap.neg_apply,neg_neg,add_comm]
  have hn : ∀ y v, 0 ≤ exteriorDerivative β y ![v,J y v] := by
    intro y v
    rw [he]
    by_cases h : mfderiv I 𝓘(ℝ,D) f y v = 0
    · rw [h,map_zero]
    exact (hρ.positive _ _ h).le
  apply ContinuousLinearMap.coe_injective
  apply (smoothOrthoFrameBasis g x).ext
  intro i
  have h0 := exact_trace_zero hk β hn x i
  rw [he] at h0
  change mfderiv I 𝓘(ℝ,D) f x (smoothOrthoFrameBasis g x i) = 0
  by_contra h
  exact (hρ.positive _ _ h).ne' h0

theorem StrictPSH.compact_constant [SigmaCompactSpace Y] [PreconnectedSpace M]
    (hρ : StrictPSH q B ρ) (hb : IsKahler q B)
    (hk : IsKahler g J) (hf : ContMDiff I 𝓘(ℝ,D) ∞ f)
    (hj : ∀ x v, mfderiv I 𝓘(ℝ,D) f x (J x v) = B (f x) (mfderiv I 𝓘(ℝ,D) f x v))
    (x y : M) : f x = f y := by
  by_contra h
  obtain ⟨φ,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ,D) isClosed_singleton isClosed_singleton (disjoint_singleton.mpr h)
  have hd := φ.contMDiff.mdifferentiable (by decide)
  have hd' := hf.mdifferentiable (by decide)
  have hz (z : M) : mfderiv I 𝓘(ℝ,ℝ) (φ ∘ f) z = 0 := by
    rw [mfderiv_comp z (hd (f z)) (hd' z),hρ.derivative_zero hb hk hf hj,
      ContinuousLinearMap.comp_zero]
  have he : φ (f x) = φ (f y) :=
    (isLocallyConstant_of_mfderiv_eq_zero (hd.comp hd') hz).apply_eq_of_preconnectedSpace x y
  exact zero_ne_one ((h₀ (mem_singleton _)).symm.trans (he.trans (h₁ (mem_singleton _))) : (0:ℝ) = 1)

end AncientKRF.Sphere
end

import FullKRF.FactorVolume
import FullKRF.SheetEstimate
import KRFExperiment.Rescale

/-! # Lemma 3.8 with explicit dimension-dependent constants -/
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

open DifferentialGeometry.Topology
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε a R S : ℝ} {m : ℕ} {A B : LeafProduct H}


variable {K : TangentJ (𝓡 n) N} 
omit [SigmaCompactSpace M]
open FormPower


def chartCost (m : ℕ) : ℝ := cost m * (4*(2*(m:ℝ)+1))

def leafThreshold (m : ℕ) (a : ℝ) : ℝ :=
  min (tubeThreshold m a) (1 / (4*(2*(m:ℝ)+1)+chartCost m))

theorem chartCost_nonneg (m : ℕ) : 0 ≤ chartCost m := by
  unfold chartCost cost
  positivity

theorem leafThreshold_pos (m : ℕ) (a : ℝ) : 0 < leafThreshold m a := by
  have hp := tubeThreshold_pos m a
  have hq := chartCost_nonneg m
  unfold leafThreshold
  positivity

theorem leafThreshold_spec (hp : 0 < ε) (h : ε ≤ leafThreshold m a) :
    ε ≤ tubeThreshold m a ∧ 4*(2*(m:ℝ)+1)*ε ≤ 1 ∧ chartCost m * ε < 1 := by
  have hq := chartCost_nonneg m
  have ht : 0 < 4*(2*(m:ℝ)+1)*ε := by positivity
  obtain ⟨hs,hb⟩ := le_min_iff.mp h
  have h' := (le_div_iff₀ (by positivity : 0 < 4*(2*(m:ℝ)+1) + chartCost m)).mp hb
  exact ⟨hs,by linarith only [h',mul_nonneg hq hp.le],by linarith only [h',ht]⟩

variable {l : ℕ} {L : TangentJ (𝓡 B.d) B.X}

/-- Equation (3.1) for the full oriented leaf through p. The reference
volume V is measured in the scalar-one normalization of the same factor.
The two marked products may coincide. -/
theorem lemma_3_8 (hn : n = 2*m) (k : IsKahler G J) (hK : IsKahler H K)
    (hx : 0 < metricScalarAt G x)
    (C : PointedComparison (scaleMetric (metricScalarAt G x) hx G) x H y ε)
    (he : ∀ z : C.U, C.complexSq J K z + C.errorSq z ≤ ε^2)
    (ha : 0 < a) (hs : ε ≤ leafThreshold m a)
    (hA : A.Einstein m S) (hS : 1/(m:ℝ) ≤ S) (hB : B.Einstein m R) (hR : a ≤ R)
    (hL : IsKahler B.g L) (hb : B.Holomorphic L K) (hd : 2*l = B.d)
    {p : M} (hp : p ∈ C.region (A.tube y (ε⁻¹/4))) :
    let U := A.tube y (ε⁻¹/2)
    let V := B.modelVolume R (ha.trans_le hR)
    let e := chartCost m * ε
    ∃ (hu : U ⊆ C.V) (hp' : p ∈ C.U) (ht : ∀ z, B.leaf (C.φ ⟨p,hp'⟩).val z ∈ U),
      let f := Subtype.val ∘ C.leafMap B hu ⟨p,hp'⟩ ht
      let I := period hL hd G J f
      (1-e) * V * (R^l)⁻¹ ≤ (metricScalarAt G x)^l * I ∧
        (metricScalarAt G x)^l * I ≤ (1+e) * V * (R^l)⁻¹ := by
  obtain ⟨hp,hp'⟩ := hp
  obtain ⟨hs,hε,_⟩ := leafThreshold_spec C.positive hs
  have hu := (model_tube_inner C.positive hs hA hS y).trans C.target_inner
  obtain ⟨ht,_⟩ := lemma_3_6 ha C.positive hs hA hS hB hR y hp' hp'
  have hn' : (n:ℝ) = 2*(m:ℝ) := by exact_mod_cast hn
  have hε' : 4*((n:ℝ)+1)*ε ≤ 1 := by rw [hn']; exact hε
  have hl : l ≤ m := by have := hB.upper; omega
  have ht' := C.sheet_estimate (k.scale hx) hK he hε' hL hb hd hl (C.φ ⟨p,hp⟩).val
    (fun z => hu (ht z))
  refine ⟨hu,hp,ht,?_⟩
  dsimp only at ht' ⊢
  rw [C.sheet_leafMap B hu ⟨p,hp⟩ ht,period_scale,B.volume hd (ha.trans_le hR),hn',
    ← mul_assoc (cost m),← mul_assoc (1 - _),← mul_assoc (1 + _)] at ht'
  exact ht'

end Paper
end AncientKRF
end

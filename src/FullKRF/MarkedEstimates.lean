import FullKRF.MarkedPeriods
import FullKRF.ProductMarking

/-! # Model and chart estimates for arbitrary marked factors -/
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

open DifferentialGeometry.Topology FormPower
variable {m : ℕ} {a ε : ℝ} {x p q : M}

omit [SigmaCompactSpace M] [T2Space M] in
/-- All factor hypotheses of Lemma 3.6 follow from the model marking. -/
theorem lemma_3_6_marked (D : MarkedFactors G J m) (ha : 0 < a)
    (he : 0 < ε) (hs : ε ≤ tubeThreshold m a) (i : Fin D.count) (hi : a ≤ D.s i)
    (y : M) (hp : p ∈ (D.B D.top).tube y (ε⁻¹/4)) (hq : q ∈ (D.B D.top).tube y (ε⁻¹/4)) :
    (D.B i).Homologous p q ((D.B D.top).tube y (ε⁻¹/2)) :=
  lemma_3_6 ha he hs (D.einstein D.top) D.max_lower (D.einstein i) hi y hp hq

omit [SigmaCompactSpace M] in
/-- The two integrals here use the original Kähler form. The map used
in (3.1) also represents the homology class in the common open region. -/
theorem lemmas_3_8_3_9 (hn : n = 2*m) (k : IsKahler G J) (ha : 0 < a)
    (hs : ε ≤ leafThreshold m a) (A : MarkedChart G J x m κ ε)
    (i : Fin A.P.count) (hi : a ≤ A.P.s i) (hp : p ∈ A.V) (hq : q ∈ A.V) :
    let U := (A.P.B A.P.top).tube A.D.y (A.D.η⁻¹/2)
    let B := A.P.B i
    let L := A.P.L i
    let s := A.P.s i
    let e := chartCost m * A.D.η
    let C := A.D.C
    ∃ (hu : U ⊆ C.V) (hp' : p ∈ C.U) (hq' : q ∈ C.U)
      (h₁ : ∀ b, B.leaf (C.φ ⟨p,hp'⟩).val b ∈ U)
      (h₂ : ∀ b, B.leaf (C.φ ⟨q,hq'⟩).val b ∈ U),
      let f := C.leafMap B hu ⟨p,hp'⟩ h₁
      let g := C.leafMap B hu ⟨q,hq'⟩ h₂
      let I := period (A.P.kahler i) (A.P.dim i) G J (Subtype.val ∘ f)
      (1-e) * A.P.V i * (s^L)⁻¹ ≤ (metricScalarAt G x)^L * I ∧
        (metricScalarAt G x)^L * I ≤ (1+e) * A.P.V i * (s^L)⁻¹ ∧
        f.Homotopic g ∧
        (∀ j : ℕ, integralSingularHomologyMap j f = integralSingularHomologyMap j g) ∧
        I = period (A.P.kahler i) (A.P.dim i) G J (Subtype.val ∘ g) := by
  have ht := A.D.le.trans hs
  obtain ⟨_,_,_,hl,hr⟩ := lemma_3_8 hn k A.D.kahler A.D.positive A.D.C A.D.error
    ha ht (A.P.einstein A.P.top) A.P.max_lower (A.P.einstein i) hi (A.P.kahler i)
    (A.P.holomorphic i) (A.P.dim i) hp
  obtain ⟨hu,hp',hq',h₁,h₂,he⟩ := lemma_3_9 k A.D.C ha (leafThreshold_spec A.D.C.positive ht).1
    (A.P.einstein A.P.top) A.P.max_lower (A.P.einstein i) hi
    (A.P.kahler i) (A.P.dim i) hp hq
  exact ⟨hu,hp',hq',h₁,h₂,hl,hr,he⟩

end Paper
end AncientKRF
end

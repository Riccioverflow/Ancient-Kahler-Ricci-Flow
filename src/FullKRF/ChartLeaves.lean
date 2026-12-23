import FullKRF.ChartRegion
import FullKRF.ModelTubes

/-! # Transport of the homologies of Lemma 3.6 to the original manifold -/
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

omit [SigmaCompactSpace M] [T2Space M] [T2Space N]

namespace PointedComparison
variable (C : PointedComparison G x H y ε) {U : Set N}

/-- The parameterization of Σ by the original complex factor. It maps
into the inverse image of U, without leaving the comparison chart. -/
def leafMap (B : LeafProduct H) (hu : U ⊆ C.V) (p : C.U)
    (hp : ∀ b, B.leaf (C.φ p).val b ∈ U) : ContinuousMap B.X (C.region U) :=
  (C.inverseOn hu).comp (B.leafIn (C.φ p).val hp)

theorem leafMap_point (hu : U ⊆ C.V) (p : C.U)
    (hp : ∀ b, B.leaf (C.φ p).val b ∈ U) :
    (C.leafMap B hu p hp (B.e.symm (C.φ p).val).1).val = p.val := by
  have hq : (C.φ p).val ∈ U := by
    simpa only [B.leaf_self] using hp (B.e.symm (C.φ p).val).1
  have hh : B.leafIn (C.φ p).val hp (B.e.symm (C.φ p).val).1 = ⟨(C.φ p).val,hq⟩ :=
    Subtype.ext (B.leaf_self _)
  unfold leafMap
  rw [ContinuousMap.comp_apply,hh]
  exact C.inverseOn_chart hu p hq

theorem leafMap_injective (hu : U ⊆ C.V) (p : C.U)
    (hp : ∀ b, B.leaf (C.φ p).val b ∈ U) : Function.Injective (C.leafMap B hu p hp) := by
  intro a b hab
  have he : B.leafIn (C.φ p).val hp a = B.leafIn (C.φ p).val hp b := C.inverseOn_injective hu hab
  have ha : B.e (a,(B.e.symm (C.φ p).val).2) = B.e (b,(B.e.symm (C.φ p).val).2) :=
    congrArg (fun z : U => z.val) he
  exact congrArg Prod.fst (B.e.injective ha)

end PointedComparison

/-- The topological assertion of Lemma 3.9. Equality is in the homology
of Uₓ itself, for all classes from the domain of the two leaves. -/
theorem lemma_3_9_homology (C : PointedComparison G x H y ε)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m a)
    (hA : A.Einstein m S) (hS : 1/(m:ℝ) ≤ S) (hB : B.Einstein m R) (hR : a ≤ R)
    {p q : M} (hp : p ∈ C.region (A.tube y (ε⁻¹/4))) (hq : q ∈ C.region (A.tube y (ε⁻¹/4))) :
    let U := A.tube y (ε⁻¹/2)
    ∃ (hu : U ⊆ C.V) (hp' : p ∈ C.U) (hq' : q ∈ C.U)
      (h₁ : ∀ b, B.leaf (C.φ ⟨p,hp'⟩).val b ∈ U)
      (h₂ : ∀ b, B.leaf (C.φ ⟨q,hq'⟩).val b ∈ U),
      let f := C.leafMap B hu ⟨p,hp'⟩ h₁
      let g := C.leafMap B hu ⟨q,hq'⟩ h₂
      f.Homotopic g ∧ ∀ i : ℕ, integralSingularHomologyMap i f = integralSingularHomologyMap i g := by
  obtain ⟨hp,hp'⟩ := hp
  obtain ⟨hq,hq'⟩ := hq
  have hu := (model_tube_inner C.positive hs hA hS y).trans C.target_inner
  obtain ⟨h₁,h₂,h,_⟩ := lemma_3_6 ha C.positive hs hA hS hB hR y hp' hq'
  have hx := (ContinuousMap.Homotopic.refl (C.inverseOn hu)).comp h
  exact ⟨hu,hp,hq,h₁,h₂,hx,fun i => integralSingularHomologyMap_homotopic i hx⟩

end Paper
end AncientKRF
end

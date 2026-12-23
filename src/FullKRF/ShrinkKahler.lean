import FullKRF.ShrinkSlices
import FullKRF.ShrinkNoncollapse
import FullKRF.ShrinkComplex
import FullKRF.RealHermitian
import FullKRF.RealFour

/-! # Weak PIC₂ Kähler compact factors of shrinking solitons -/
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

namespace CompactShrink
variable (C : CompactShrink.{u} n)

theorem symmetric_kahler {K : TangentJ (𝓡 n) C.X} (hk : IsKahler C.g K) :
    GlobalSymmetry C.g := by
  by_cases hn : n ≤ 3
  · obtain ⟨Q⟩ := lemma_2_3_le_three C.soliton hn
    exact Q.compact_factor.1
  let : NeZero n := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 C.X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace C.X := Manifold.metrizableSpace (𝓡 n) C.X
  let : T3Space C.X := inferInstance
  let : T2Space (TangentBundle (𝓡 n) C.X) := inferInstance
  obtain ⟨k,hk'⟩ := C.nc
  have hd : KahlerData C.soliton.ancient K k :=
    ⟨C.soliton.ancient_kahler hk,(C.soliton.ancient_pic C.pic).bk K,C.soliton.ancient_nc hk'⟩
  have hs := symmetry_of_hermitian hd.solution.theorem_3_3_compact
    (by norm_num : -(1/2:ℝ) ≤ 0)
  rwa [C.soliton.ancient_slice] at hs

theorem kahler_rigidity {K : TangentJ (𝓡 n) C.X} (hk : IsKahler C.g K) :
    GlobalSymmetry C.g ∧ (∀ y (a b : TangentSpace (𝓡 n) y),
      ricciTensor C.g y a b = 1/2 * C.g.inner y a b) ∧ (∀ y, C.ψ y = (n:ℝ)/2) := by
  have hs := C.symmetric_kahler hk
  have he := C.einstein_of_constant hs.parallel.scalar_constant
  exact ⟨hs,he,C.potential_of_einstein he⟩

end CompactShrink

omit [SigmaCompactSpace M] [T2Space M] in
theorem ShrinkCover.classify_kahler {f : C^∞⟮𝓡 n,M;ℝ⟯} (P : ShrinkCover G f)
    {K : TangentJ (𝓡 P.k) P.C.X} (hk : IsKahler P.C.g K) :
    ∃ Q : RealPresentation G, Q.k = P.k ∧ Centered Q f := by
  obtain ⟨hs,he,_⟩ := P.C.kahler_rigidity hk
  exact ⟨P.toPresentation hs he,rfl,P.centered hs he⟩

end Paper
end AncientKRF
end

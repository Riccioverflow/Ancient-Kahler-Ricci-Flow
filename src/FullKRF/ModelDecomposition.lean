import FullKRF.BlockList
import FullKRF.ModelTubes

/-! # Decomposition and maximal scalar estimates following Definition 3.4 -/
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

variable {m : ℕ}
open CompactBlock TwoPlanes

theorem KahlerPresentation.block_scalar (P : KahlerPresentation F J m)
    (nc : F.Noncollapsed κ) (hs : ∀ x, F.S.scalar 0 x = 1) :
    (P.block nc hs).scalar = 1 := by
  let x : P.A.X := Classical.arbitrary _
  rw [← (P.block nc hs).constant x]
  exact (P.scalar (t := 0) le_rfl (x,0)).symm.trans (hs _)

theorem InKahlerModels.decomposition (h : InKahlerModels G J m κ) :
    ∃ (F : AncientFlow (𝓡 n) M) (P : KahlerPresentation F J m)
      (nc : F.Noncollapsed κ) (hs : ∀ x, F.S.scalar 0 x = 1)
      (S : Decomposition (P.block nc hs)),
      F.S.metric 0 = G ∧ F.KappaSolution J κ ∧ S.count ≤ m ∧
      (∑ i, (S.factor i).scalar = 1) ∧
      (∀ i, NoCompactSplit (S.factor i).g ∧ SimplyConnectedSpace (S.factor i).X ∧
        CompactHermitianSymmetric (S.factor i).F (S.factor i).J ∧
        0 < (S.factor i).scalar ∧ Einstein (S.factor i).g ((S.factor i).scalar / (S.factor i).d)) ∧
      ∃ j, (∀ i, (S.factor i).scalar ≤ (S.factor j).scalar) ∧
        1/(m:ℝ) ≤ (S.factor j).scalar ∧ (S.factor j).scalar ≤ 1 := by
  obtain ⟨F,rfl,hF,⟨P⟩⟩ := h.solution
  have hs : ∀ x, F.S.scalar 0 x = 1 := h.1
  obtain ⟨S⟩ := (P.block hF.nc hs).decomposes
  have hc : S.count ≤ m := by
    have hb : 2*S.count ≤ 2*P.k := S.twice_count
    have := P.lt
    omega
  have hu := S.scalar_sum.trans (P.block_scalar hF.nc hs)
  have he (i : Fin S.count) := (S.factor i).einstein (S.each i)
  refine ⟨F,P,hF.nc,hs,S,rfl,hF,hc,hu,
    fun i => ⟨S.each i,(S.factor i).simply,(S.factor i).symmetric,he i⟩,?_⟩
  let : Nonempty (Fin S.count) := ⟨⟨0,S.positive⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => (S.factor i).scalar) Finset.univ_nonempty
  have hm i := hj i (Finset.mem_univ _)
  exact ⟨j,hm,max_factor_scalar _ j (by simpa using hc) (fun i => (he i).1.le) hu hm⟩

end Paper
end AncientKRF
end

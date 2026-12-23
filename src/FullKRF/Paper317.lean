import FullKRF.ObcEstimate
import FullKRF.ObcComplex
import FullKRF.LowCorollaries

/-! # Corollary 3.17 on complete ancient Kähler flows with nonnegative orthogonal bisectional curvature -/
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

open Orthogonal Factor Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]

/-- No curvature upper bound or noncollapsing is needed to improve the sign. -/
theorem OrthogonalBK.bk (h : OrthogonalBK F J) (hj : F.Kahler J) : F.HasBK J := by
  by_cases hd : n ≤ 3
  · exact (weakPIC2_le_three F hd).bk J
  have : NeZero n := ⟨by omega⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have ho := fun t (ht : t < 0) x => h.real hj t ht.le x
  apply bk_through_zero hj
  intro t ht x u v
  let f := fun δ : ℝ => test (F.S.metric t) J δ δ u v
  have hc : Continuous f := by unfold f test; fun_prop
  have h₁ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have h₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 1 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ f δ := by
    filter_upwards [h₁,h₂] with δ hp hq
    let a := t - 4 / δ
    have ha : a < t := sub_lt_self _ (by positivity)
    obtain ⟨W,U,hw⟩ := window_exists F x a ht
    have hz := center_estimate hj hw ho ha ht hp hq u v
    have eq : 4 / (t-a) = δ := by
      unfold a
      rw [sub_sub_cancel]
      field_simp
    rw [eq] at hz
    exact hz
  have hp : 0 ≤ f 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    hc.continuousAt.continuousWithinAt.tendsto he
  simpa only [f,test,zero_mul,add_zero] using hp

theorem corollary_3_17 (hj : F.Kahler J) (hc : F.Noncollapsed κ)
    (h : OrthogonalBK F J ∨ WeakPIC F) :
    ∃ m k : ℕ, n = 2*m ∧ k ≤ m ∧
      ∃ B : RicciFactor.{u} (2*k) (κ / 4^(m-k)),
        CompactHermitianSymmetric B.flow B.complex ∧ Product.Models B (m-k) F J := by
  have hb := ((orthogonalBK_or_pic hj).mp h).bk hj
  exact (show KahlerData F J κ from ⟨hj,hb,hc⟩).solution.theorem_3_3_product.2

end Paper
end AncientKRF
end

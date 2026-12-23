import KRFRank.TrimIntegral

/-! # A positive m-th derivative moment supported away from the critical values -/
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
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


theorem TwoLevels.regular_test (h : TwoLevels G f m d e r p q)
    (hs : gradientRicciSoliton G f 1) (hn : hamiltonNormalized G f 1)
    (hgap : f p < f q) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧
      (∀ x, gradFun G f x = 0 → P =ᶠ[𝓝 (f x)] 0) ∧ 0 < testMoment G f m P := by
  let a := f p
  let b := f q
  let l := m+1-e
  have hel : e + l = m+1 := by unfold l; have := h.right.2; omega
  let P := endPoly a b e l
  let Y := testMoment G f m P
  have hy : 0 < Y := h.positive_test hs hn hgap
  obtain ⟨ha,hb⟩ := h.estimates hs hn
  obtain ⟨C,hC,h₁⟩ := ha.trim_integral b e l m (by have := h.sum; omega)
  obtain ⟨D,hD,h₂⟩ := hb.trim_integral a l e m (by omega)
  have hab : 0 < b-a := sub_pos.mpr hgap
  have hc : 0 < C+D+1 := by positivity
  obtain ⟨ε,hε,hε'⟩ := exists_between (show 0 < min 1 (min (b-a) (Y/(C+D+1))) by positivity)
  obtain ⟨hε₁,hε₂,hε₃⟩ := (lt_min_iff.mp hε').imp_right lt_min_iff.mp
  have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε,hε₁.le⟩
  let U := endTrim 1 a b e l ε
  let V := endTrim (-1) b a l e ε
  have hp : ContDiff ℝ ∞ P := endPoly_smooth _ _ _ _
  have hu : ContDiff ℝ ∞ U := endTrim_smooth _ _ _ _ _ ε
  have hv : ContDiff ℝ ∞ V := endTrim_smooth _ _ _ _ _ ε
  refine ⟨P-U-V,(hp.sub hu).sub hv,?_,?_⟩
  · intro x hx
    rcases h.levels x hx with hx|hx
    · rw [hx]
      filter_upwards [Iio_mem_nhds (show a < a+ε/2 by linarith only [hε]),
        Iio_mem_nhds (show a < b-ε by linarith only [hε₂])] with t ht ht'
      change endPoly a b e l t - endTrim 1 a b e l ε t - endTrim (-1) b a l e ε t = 0
      rw [endTrim_inner e l hε (by linarith only [show t < a+ε/2 from ht]),
        endTrim_outer l e hε (by linarith only [show t < b-ε from ht']),sub_self,sub_zero]
    rw [hx]
    filter_upwards [Ioi_mem_nhds (show b-ε/2 < b by linarith only [hε]),
      Ioi_mem_nhds (show a+ε < b by linarith only [hε₂])] with t ht ht'
    change endPoly a b e l t - endTrim 1 a b e l ε t - endTrim (-1) b a l e ε t = 0
    rw [endTrim_outer e l hε (by linarith only [show a+ε < t from ht']),
      endTrim_inner l e hε (by linarith only [show b-ε/2 < t from ht]),sub_zero]
    unfold endPoly
    rw [mul_comm,sub_self]
  rw [testMoment_sub (P := P-U) G f m (hp.sub hu) hv,testMoment_sub G f m hp hu]
  have h₃ : testMoment G f m U ≤ C * ε := h₁ ε he
  have h₄ : testMoment G f m V ≤ D * ε := h₂ ε he
  change 0 < Y - _ - _
  linarith only [h₃,h₄,hε,(lt_div_iff₀ hc).mp hε₃]

end Soliton
end AncientKRF
end

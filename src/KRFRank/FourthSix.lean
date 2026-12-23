import KRFRank.MiddleSix

/-! # Strict inequality for the centered fourth powers of the critical offsets -/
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


open Newton
variable [NeZero n] {h : StrictShrinker G J f} {L : List ℝ} {S : Finset M}
variable {x y : M} {a b t : ℝ} {H : FastSlice h p q r}

omit [SigmaCompactSpace M] in
theorem FastSlice.center_selected (H : FastSlice h p q r) (hn : n = 6)
    (hS : ∀ y, y ∈ S ↔ gradFun G f y = 0 ∧ f y ≠ 3) :
    Selected G f 3 [3,3] S := by
  constructor
  · intro y hy
    obtain ⟨h₁,h₂⟩ := (hS y).mp hy
    exact ⟨h₁,H.regular_levels_six hn h₁ h₂⟩
  intro y hy
  by_cases he : f y = 3
  · rw [he]
    refine .inr ⟨1,by decide,?_,by simpa using rootsProduct_root [] [] 3 2⟩
    exact fun z hz =>
      (H.nullity_at_six hn hz.1).elim (fun e => e.trans_le (by decide)) (fun h => h.1.le)
  exact .inl ⟨(hS _).mpr ⟨hy,he⟩,
    fun _ h' => H.regular_levels_six hn h'.1 (fun e => he (h'.2.symm.trans e))⟩

theorem FastSlice.fourth_six (H : FastSlice h p q r) (hn : n = 6)
    (hS : ∀ y, y ∈ S ↔ gradFun G f y = 0 ∧ f y ≠ 3) :
    ∑ y ∈ S, (3-f y)^4 / coeff G y 3 < 0 := by
  have h₀ := first_moment_pos h.soliton h.normalized ⟨p,q,H.gap.ne⟩
  have he : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)):ℝ)/2 = 3 := by
    rw [finrank_euclideanSpace_fin,hn]
    norm_num
  rw [he] at h₀
  have hs := (H.center_selected hn hS).cons 3
  have hi := H.affine_selected (m := 3) hn hs rfl 3
  have heq : (∫ x, 3 - f x ∂μg G) = -(∫ x, f x - 3 ∂μg G) := by
    rw [← integral_neg]
    simp only [neg_sub]
  rw [heq] at hi
  have ht : (2*Real.pi)^3 * ∑ y ∈ S, (3-f y)^4 / coeff G y 3 < 0 := by
    have he' (y : M) :
        (((3:ℕ):ℝ)+1) * 3 - ([3,3,3] : List ℝ).sum - f y = 3-f y := by norm_num
    have hu : ∀ y : M, (3-f y)^4 / coeff G y 3 =
        ((((3:ℕ):ℝ)+1) * 3 - ([3,3,3] : List ℝ).sum - f y) *
        signedRatio G f 3 [3,3,3] y := by
      intro y
      rw [he',signedRatio]
      simp only [rootsProduct]
      ring
    simp_rw [hu]
    rw [← hi]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos h₀)
  exact neg_of_mul_neg_right ht (by positivity)


end Soliton
end AncientKRF
end

import KRFRank.PastBall
import KRFRank.EarlierBalls
import KRFFactor.Flat

/-! # Transferring slice noncollapse from a product using the ancient Harnack inequality -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u v
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ} [NeZero n]
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

variable {m : ℕ} [NeZero m]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [T2Space (TangentBundle (𝓡 m) X)] [ConnectedSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}

set_option backward.isDefEq.respectTransparency false

theorem nc_of_earlier_balls (hk : F.Kahler J) (hb : F.HasBK J)
    (hc : F.UniformCurvature) {δ c : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hp : 0 < c)
    (hv : ∀ t ≤ 0, ∀ r > (0:ℝ), ∀ p : M,
      ENNReal.ofReal c * ENNReal.ofReal (δ*r)^n ≤ vol (F.S.metric (t-r^2)) p (δ*r)) :
    F.Noncollapsed (c * δ^n / volumeLoss n) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using NeZero.ne n⟩
  have hl := volumeLoss_pos n
  intro t ht
  refine ⟨by positivity,fun p r hr hs => ?_⟩
  have hh := past_ball_comparison hk hb hc ht hr p hs
  rw [finrank_euclideanSpace_fin] at hh ⊢
  have hv' := (hv t ht r hr p).trans ((MeasureTheory.measure_mono
    (riemannianBallOf_mono (F.S.metric (t-r^2)) p (mul_le_of_le_one_left hr.le hd'))).trans hh)
  rw [mul_comm (ENNReal.ofReal (volumeLoss n))] at hv'
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hl).ne' ENNReal.ofReal_ne_top).mp
  refine le_trans (le_of_eq ?_) hv'
  rw [← ENNReal.ofReal_pow hr.le,← ENNReal.ofReal_pow (mul_pos hd hr).le,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hp.le,mul_pow]
  congr 1
  field_simp

theorem kappa_of_product_nc
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    (nc : ∀ t ≤ 0, SliceNoncollapsed ((F.S.metric t).prod (G.S.metric t)) κ) :
    ∃ a b : ℝ, F.KappaSolution J a ∧ G.KappaSolution U b := by
  obtain ⟨δ,hd,hd',c,hc,d,hd₁,h⟩ := earlier_balls hk hb hi hk' hb' hi' nc
  have h₁ := uniform_of_type hi
  have h₂ := uniform_of_type hi'
  have ha := nc_of_earlier_balls hk hb h₁ hd hd' hc
    (fun t ht r hr p => (h t ht r hr p (Classical.arbitrary X)).1)
  have hb₁ := nc_of_earlier_balls hk' hb' h₂ hd hd' hd₁
    (fun t ht r hr q => (h t ht r hr (Classical.arbitrary M) q).2)
  exact ⟨_,_,⟨hk,hb,h₁,ha⟩,⟨hk',hb',h₂,hb₁⟩⟩

end AncientKRF.Factor
end

import KRFProduct.Descend
import DifferentialGeometry.Geometry.Metric.Pullback.Product

/-! # Combining successive time-independent splittings. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

namespace AncientKRF.Product
set_option maxHeartbeats 900000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Type*} [TopologicalSpace L] {K : ModelWithCorners ℝ V L}
  {B : Type*} [TopologicalSpace B] [ChartedSpace L B] [IsManifold K ∞ B] [T2Space B]

local notation "R" => 𝓘(ℝ,ℝ)

def combine (Φ : (B × ℝ) ≃ₘ⟮K.prod R,J⟯ N) (Ψ : M ≃ₘ⟮I,K⟯ B) :
    (M × ℝ) ≃ₘ⟮I.prod R,J⟯ N :=
  (Ψ.prodCongr (Diffeomorph.refl R ℝ ∞)).trans Φ

omit [FiniteDimensional ℝ F] [T2Space N] in
theorem combine_iso (Φ : (B × ℝ) ≃ₘ⟮K.prod R,J⟯ N) (Ψ : M ≃ₘ⟮I,K⟯ B)
    {k : SmoothRiemannianMetric J N} {h : SmoothRiemannianMetric K B}
    {g : SmoothRiemannianMetric I M}
    (a : pullbackMetricCross k Φ = h.prod (euclideanMetric (E := ℝ)))
    (b : pullbackMetricCross h Ψ = g) :
    pullbackMetricCross k (combine Φ Ψ) = g.prod (euclideanMetric (E := ℝ)) := by
  unfold combine
  rw [← pullbackMetricCross_trans, a, pullbackMetricCross_prodCongr, b,
    pullbackMetricCross_refl]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
  [T2Space M] [T2Space B] [T2Space N] [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold K ∞ B] in
theorem combine_deriv (Φ : (B × ℝ) ≃ₘ⟮K.prod R,J⟯ N) (Ψ : M ≃ₘ⟮I,K⟯ B)
    (p : M × ℝ) (v : TangentSpace I p.1) (a : ℝ) :
    mfderiv (I.prod R) J (combine Φ Ψ) p (v,a) =
      mfderiv (K.prod R) J Φ (Ψ p.1,p.2) (mfderiv I K Ψ p.1 v,a) := by
  let D := Ψ.prodCongr (Diffeomorph.refl R ℝ ∞)
  have e : mfderiv (I.prod R) (K.prod R) D p (v,a) = (mfderiv I K Ψ p.1 v,a) := by
    change mfderiv (I.prod R) (K.prod R) (Prod.map Ψ id) p (v,a) = _
    have md : MDifferentiableAt R R id p.2 := mdifferentiableAt_id
    rw [mfderiv_prodMap (Ψ.contMDiff.mdifferentiableAt (by simp)) md, mfderiv_id]
    rfl
  change mfderiv (I.prod R) J (Φ ∘ D) p (v,a) = _
  rw [mfderiv_comp p (Φ.contMDiff.mdifferentiableAt (by simp))
    (D.contMDiff.mdifferentiableAt (by simp))]
  exact congrArg (mfderiv (K.prod R) J Φ (D p)) e

end AncientKRF.Product

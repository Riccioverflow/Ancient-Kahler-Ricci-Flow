import KRFSurface.Reflection
import KRFSurface.Symmetry

/-! # Theorem 3.3 in complex dimension one -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF.Surface
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
universe u
variable {n : ℕ}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
private theorem symmetries {T : ℝ} (e : TwoSphere ≃ₘ⟮𝓡 2,𝓡 n⟯ M)
    (hg : ∀ t ≤ 0, ∀ x v w,
        (F.S.metric t).inner (e x) (mfderiv (𝓡 2) (𝓡 n) e x v) (mfderiv (𝓡 2) (𝓡 n) e x w) =
          (2 * (T-t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w)
    (p : M) :
    ∃ s : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M, s p = p ∧ Function.Involutive s ∧
      (∀ v : TangentSpace (𝓡 n) p, mfderiv (𝓡 n) (𝓡 n) s p v = -v) ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) s = F.S.metric t := by
  obtain ⟨a,rfl⟩ := e.surjective p
  obtain ⟨r,ha,hi,hd,hr⟩ := reflection a
  let s := e.symm.trans (r.trans e)
  have he (x : TwoSphere) : s (e x) = e (r x) := by simp [s]
  let D (x : TwoSphere) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 2) (𝓡 n) e x
  let B := mfderiv (𝓡 n) (𝓡 n) s
  have hD (x : TwoSphere) : Function.Surjective (D x) :=
    (e.mfderivToContinuousLinearEquiv (by decide) x).surjective
  have hb (x : TwoSphere) (v : TangentSpace (𝓡 2) x) :
      B (e x) (D x v) = D (r x) (mfderiv (𝓡 2) (𝓡 2) r x v) := by
    have hc : (s : M → M) ∘ e = (e : TwoSphere → M) ∘ r := funext he
    have eq := congrArg (fun f : TwoSphere → M =>
      (mfderiv (𝓡 2) (𝓡 n) f x v : EuclideanSpace ℝ (Fin n))) hc
    rw [mfderiv_comp_apply x (s.contMDiff.mdifferentiableAt (by decide))
      (e.contMDiff.mdifferentiableAt (by decide)), mfderiv_comp_apply x
      (e.contMDiff.mdifferentiableAt (by decide)) (r.contMDiff.mdifferentiableAt (by decide))] at eq
    exact eq
  refine ⟨s,(he a).trans (congrArg e ha),?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change s (s (e x)) = e x
    rw [he,he,hi x]
  · intro v
    obtain ⟨w,hw⟩ := hD a v
    change B (e a) v = -v
    rw [← hw,hb,hd,ha]
    exact map_neg (D a) w
  · intro t ht
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨u,hu⟩ := hD x v
    obtain ⟨z,hz⟩ := hD x w
    rw [pullbackMetricCross_inner]
    let G (q : M) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (F.S.metric t).inner q
    change G (s (e x)) (B (e x) v) (B (e x) w) = G (e x) v w
    rw [← hu,← hz,hb,hb,he]
    exact (hg t ht (r x) _ _).trans ((congrArg (fun z => (2*(T-t))*z) (hr x u z)).trans
      (hg t ht x u z).symm)

/-- Classification on the original surface. Neither a sign choice for the
complex structure nor a covering or compactness hypothesis is required. -/
theorem theorem_3_3 (h : F.KappaSolution J κ) (hn : n = 2) :
    (∀ p, ComplexEuclidean F J p) ∨
    (CompactHermitianSymmetric F J ∧ SimplyConnectedSpace M ∧
      Cover.NonnegativeOperator (F.S.metric 0) ∧
      ∀ x (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < ricciTensor (F.S.metric 0) x v v) := by
  rcases h.flat_or_positive with hf | ⟨t,ht,z,_,hz⟩
  · exact Or.inl hf
  obtain ⟨hc,hs,ho,hr,_,_,e,hg⟩ := round h hn ht hz
  let : CompactSpace M := hc
  exact Or.inr ⟨compact_symmetric_of_involutions h.kahler (symmetries e hg),hs,ho,hr⟩

end AncientKRF.Surface
end

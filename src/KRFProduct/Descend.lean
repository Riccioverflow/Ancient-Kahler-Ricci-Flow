import KRFProduct.Second

/-! # Pulling the orthogonal field back through the actual cylinder isometry. -/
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
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace F] [T2Space M] [T2Space N] in
theorem push_back (Φ : M ≃ₘ⟮I,J⟯ N) (Y : SmoothField J N) (x : M) :
    mfderiv I J Φ x (pushFwdSectionCross Φ.symm Y x) = Y (Φ x) :=
  (Φ.isInvertible_mfderiv (x := x) (by simp)).self_apply_inverse (Y (Φ x))

omit [CompleteSpace F] in
theorem descend {g : ℝ → SmoothRiemannianMetric I M}
    {k : ℝ → SmoothRiemannianMetric J N}
    {X Y : SmoothField J N}
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ,ℝ),J⟯ N)
    (iso : ∀ t, pullbackMetricCross (k t) Φ = (g t).prod (euclideanMetric (E := ℝ)))
    (vertical : ∀ y r c, mfderiv (I.prod 𝓘(ℝ,ℝ)) J Φ (y,r) (0,c) = c • X (Φ (y,r)))
    (hy : CommonUnit k Y) (orth : ∀ x, (k 0).inner x (X x) (Y x) = 0) :
    ∃ Z : SmoothField I M, CommonUnit g Z ∧ ∀ p : M × ℝ,
      mfderiv (I.prod 𝓘(ℝ,ℝ)) J Φ p (Z p.1,0) = Y (Φ p) := by
  let W := pushFwdSectionCross Φ.symm Y
  have u : CommonUnit (fun t => (g t).prod (euclideanMetric (E := ℝ))) W := by
    have eq : (fun t => pullbackMetricCross (k t) Φ) =
        (fun t => (g t).prod (euclideanMetric (E := ℝ))) := funext iso
    rw [← eq]
    exact hy.image Φ.symm
  have z (p : M × ℝ) : (W p).2 = 0 := by
    obtain ⟨x,s⟩ := p
    have v := vertical x s 1
    rw [one_smul] at v
    have eq := prod_inner (g 0) (x,s) (0,1) (W (x,s))
    rw [← iso 0,pullbackMetricCross_inner (k 0) Φ (x,s) (0,1) (W (x,s)),v, push_back Φ Y (x,s),orth] at eq
    have a : (g 0).inner x 0 (W (x,s)).1 = 0 := by rw [map_zero]; rfl
    change 0 = (g 0).inner x 0 (W (x,s)).1 + (1 : ℝ) * (W (x,s)).2 at eq
    rw [a,zero_add,one_mul] at eq
    exact eq.symm
  refine ⟨slice W 0, u.slice z, ?_⟩
  intro p
  have e : W p = (slice W 0 p.1,0) := Prod.ext (fiber_eq _ W (u.parallel 0) p.1 p.2) (z p)
  exact (congrArg (mfderiv (I.prod 𝓘(ℝ,ℝ)) J Φ p) e.symm).trans (push_back Φ Y p)

end AncientKRF.Product

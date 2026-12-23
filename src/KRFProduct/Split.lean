import KRFProduct.Line

/-! # A time-independent real line factor with specified vertical field. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
namespace AncientKRF.Product
set_option maxHeartbeats 900000

universe u
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The isometry and the vertical generator do not depend on the time parameter. -/
structure LineSplit (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ,E) M)
    (X : SmoothField 𝓘(ℝ,E) M) (m : ℕ) where
  N : Type u
  [topology : TopologicalSpace N]
  [charted : ChartedSpace (MorseModel m) N]
  [smooth : IsManifold 𝓘(ℝ,MorseModel m) ∞ N]
  [t2 : T2Space N]
  [sigma : SigmaCompactSpace N]
  [simply : SimplyConnectedSpace N]
  h : ℝ → SmoothRiemannianMetric 𝓘(ℝ,MorseModel m) N
  F : Diffeomorph (𝓘(ℝ,MorseModel m).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) (N × ℝ) M ∞
  complete : ∀ t, RiemannianMetricComplete (h t)
  iso : ∀ t, pullbackMetricCross (g t) F = (h t).prod (euclideanMetric (E := ℝ))
  vertical : ∀ y r c, mfderiv (𝓘(ℝ,MorseModel m).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E)
    F (y,r) (0,c) = c • X (F (y,r))

variable [SigmaCompactSpace M] [SimplyConnectedSpace M]

theorem split_line {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ,E) M}
    {X : SmoothField 𝓘(ℝ,E) M} (hu : CommonUnit g X)
    (hc : ∀ t, RiemannianMetricComplete (g t))
    {m : ℕ} (dim : Module.finrank ℝ E = m + 1) :
    Nonempty (LineSplit g X m) := by
  let L : E ≃L[ℝ] MorseModel (m+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel,dim])
  let J := 𝓘(ℝ,MorseModel (m+1))
  let _ := linearRechart (M := M) L
  have : IsManifold J ∞ M := linearRechart_isManifold (M := M) L ∞
  let Φ : M ≃ₘ⟮𝓘(ℝ,E),J⟯ M := linearRechartDiffeomorph L ∞
  let k := fun t => pullbackMetricCross (g t) Φ.symm
  have c (t : ℝ) : RiemannianMetricComplete (k t) :=
    RiemannianMetricComplete.pullbackCross (g t) Φ.symm (hc t)
  have u := hu.image Φ
  obtain ⟨N,nt,nc,ns,n₂,nσ,h,F,_,nπ,hc',iso,_,vert⟩ :=
    exists_global_product_metric_family_from_common_parallel_unit_section
      (m := m) k 0 (c 0) (pushFwdSectionCross Φ X) u.unit u.parallel u.dual
  let A := 𝓘(ℝ,MorseModel m).prod 𝓘(ℝ,ℝ)
  refine ⟨⟨N,h,F.trans Φ.symm,fun t => hc' t (c t),?_,?_⟩⟩
  · intro t
    rw [← pullbackMetricCross_trans]
    exact iso t
  · intro y r a
    change mfderiv A 𝓘(ℝ,E) (Φ.symm ∘ F) (y,r) (0,a) = a • X (Φ.symm (F (y,r)))
    rw [mfderiv_comp (I' := J) (y,r) (Φ.symm.contMDiff.mdifferentiableAt (by simp))
      (F.contMDiff.mdifferentiableAt (by simp))]
    change mfderiv J 𝓘(ℝ,E) Φ.symm (F (y,r)) (mfderiv A J F (y,r) (0,a)) = _
    rw [vert, map_smul]
    exact congrArg (a • ·) ((Φ.symm.isInvertible_mfderiv (x := F (y,r)) (by simp)).self_apply_inverse
      (X (Φ.symm (F (y,r)))))

end AncientKRF.Product

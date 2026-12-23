import FullKRF.RealModuli

/-! # Zero-dimensional symmetric factor and the trivial quotient -/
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
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

/-- The identity is a covering by the one-sheeted trivialization. -/
theorem identity_cover (X : Type*) [TopologicalSpace X] : IsCoveringMap (id : X → X) := by
  let T : Trivialization Unit (id : X → X) :=
    { toOpenPartialHomeomorph := (Homeomorph.prodUnique X Unit).symm.toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by simp
      proj_toFun := by intro p hp; rfl }
  exact IsCoveringMap.mk (f := (id : X → X)) (fun _ : X => Unit)
    (fun _ => T) (fun x => Set.mem_univ x)

theorem point_factor : ∃ N : RealFactor.{u} 0, Subsingleton N.X := by
  let X := PUnit.{u+1}
  let E := EuclideanSpace ℝ (Fin 0)
  let q : X ≃ₜ E := {
    toFun := fun _ => 0
    invFun := fun _ => PUnit.unit
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }
  let : ChartedSpace E X := q.isOpenEmbedding.singletonChartedSpace
  let : IsManifold (𝓡 0) ∞ X := q.isOpenEmbedding.isManifold_singleton
  let e : X ≃ₘ⟮𝓡 0,𝓡 0⟯ E :=
    { toEquiv := q.toEquiv
      contMDiff_toFun := contMDiff_const
      contMDiff_invFun := contMDiff_const }
  let g := pullbackMetricCross euclideanMetric e
  have hs : GlobalSymmetry g := by
    intro p
    refine ⟨Diffeomorph.refl (𝓡 0) X ∞,rfl,fun _ => rfl,fun _ => ?_,?_⟩
    · exact Subsingleton.elim (α := E) _ _
    · rw [pullbackMetricCross_refl]
  refine ⟨{X := X, g := g, symm := hs, einstein := ?_},(inferInstance : Subsingleton X)⟩
  intro p v w
  rw [show v = 0 from Subsingleton.elim (α := E) _ _]
  simp

omit [SigmaCompactSpace M] [T2Space M] in
/-- A global isometry to the product gives a presentation with trivial deck group. -/
theorem presentation_of_isometry {k m : ℕ} (hd : k + m = n) (N : RealFactor.{u} k)
    (e : N.total m ≃ₘ⟮(𝓡 k).prod (𝓡 m),𝓡 n⟯ M)
    (he : pullbackMetricCross G e = N.bar m) :
    ∃ P : RealPresentation G, P.k = k ∧ Subsingleton (coveringDeckGroup P.projection) := by
  have hc : IsCoveringMap e := (identity_cover M).comp_homeomorph e.toHomeomorph
  have hf : Subsingleton (coveringDeckGroup e) := by
    constructor
    intro a b
    apply Subtype.ext
    apply Equiv.ext
    intro z
    exact e.injective ((coveringDeckGroup_map a z).trans (coveringDeckGroup_map b z).symm)
  have hp : localPullMetric G e e.isLocalDiffeomorph = N.bar m := by
    rw [← he]
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner]
    rfl
  exact ⟨⟨k,m,hd,N,e,e.isLocalDiffeomorph,e.surjective,hc,hp,inferInstance⟩,rfl,hf⟩

end Paper
end AncientKRF
end

import KRFFactor.Slice
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # Transport of a shrinking potential through a product isometry -/

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Factor
set_option maxHeartbeats 1600000

variable {E F H K M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] [T2Space X]

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

variable {D A P : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace A] {L : ModelWithCorners ℝ D A} [L.Boundaryless]
  [TopologicalSpace P] [ChartedSpace A P] [IsManifold L ∞ P] [T2Space P]

/-- Transport along the isometry, then restrict to the second factor.
The product coordinates may use a different model from the pointed limit. -/
theorem factor_shrinker {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J X}
    {k : SmoothRiemannianMetric L P} {f : C^∞⟮L, P; ℝ⟯} {σ : ℝ}
    (hs : gradientRicciSoliton k f σ) (e : (M × X) ≃ₘ⟮I.prod J, L⟯ P)
    (he : pullbackMetricCross k e = g.prod h) (q : M) :
    ∃ u : C^∞⟮J, X; ℝ⟯, (∀ x, u x = f (e (q,x))) ∧ gradientRicciSoliton h u σ := by
  have hh := gradientRicciSoliton_pullbackCross hs e
  rw [he] at hh
  exact ⟨_,fun _ => rfl,slice_shrinker hh q⟩

omit [T2Space X] [T2Space P] in
theorem factor_sublevel (e : M × X ≃ₜ P) (q : M) {f : P → ℝ} {u : X → ℝ}
    (hu : ∀ x, u x = f (e (q,x))) {b : ℝ} (hb : IsCompact {y | f y ≤ b}) :
    IsCompact {x | u x ≤ b} := by
  let s := e ⁻¹' {y | f y ≤ b} ∩ Prod.fst ⁻¹' ({q} : Set M)
  have hs : IsCompact s :=
    (e.isCompact_preimage.mpr hb).inter_right (isClosed_singleton.preimage continuous_fst)
  have he : Prod.snd '' s = {x | u x ≤ b} := by
    ext x
    constructor
    · rintro ⟨⟨p,y⟩,⟨hp,hq⟩,rfl⟩
      change p = q at hq
      subst p
      exact (hu y).trans_le hp
    · intro hx
      exact ⟨(q,x),⟨(hu x).symm.trans_le hx,rfl⟩,rfl⟩
  rw [← he]
  exact hs.image continuous_snd

end AncientKRF.Factor
end

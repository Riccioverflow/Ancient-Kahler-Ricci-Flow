import FullKRF.RealSlices

/-! # The shrinker and convergence conclusions before model classification -/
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
open RealBackward
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- The geometric properties to which the separate classification of
Lemma 2.3 is to be applied. -/
structure LimitShrinker (G : SmoothRiemannianMetric (𝓡 n) M) (κ : ℝ) : Prop where
  potential : ∃ f : C^∞⟮𝓡 n,M;ℝ⟯, RicciShrinker G f
  pic : ∀ x, PIC2 (paperRm G x)
  nc : SliceNoncollapsed G κ
  nonflat : ∀ x, metricRm04At G x ≠ 0

theorem normalized_slices [NeZero n] [T2Space (TangentBundle (𝓡 n) M)]
    {B : Train F κ} (c : Seed B) (p : M) (hp : ∀ i, B.p i = p) (hn : Nonflat F)
    {τ : ℝ} (hτ : 0 < τ) :
    LimitShrinker (scaleMetric τ⁻¹ (inv_pos.mpr hτ) ((limit c).metric (-τ))) κ := by
  have hc := full c
  have hs := neg_lt_zero.mpr hτ
  refine ⟨ratio_shrinker c p hp hn.two_le hτ,fun x => (hc.pic _ hs x).scale _,
    (noncollapse_scale_iff _ _ _).mpr (hc.nc _ hs),?_⟩
  let : ConnectedSpace M := c.sourceConn
  obtain ⟨a,ha,y,hy⟩ := hn
  obtain ⟨_,_,hl⟩ := all_times c p hp ha hy
  intro x hflat
  have he := metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ hflat
  rw [scalar_scale,inv_inv] at he
  exact (mul_pos hτ ((hl _ hs).2 x)).ne he.symm

/-- Shrinker part of Lemma 2.9(ii). The first scales may have either sign.
After a finite shift, one subsequence works simultaneously at every negative
time. This does not assert the finite-quotient description of the model. -/
theorem lemma_2_9_ii_slices [ConnectedSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (p : M) (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    ∃ (N : ℕ) (hp : ∀ i : ℕ, 0 < T (i+N))
      (hu : Tendsto (fun i : ℕ => T (i+N)) atTop atTop)
      (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M))
      (c : Seed (train h hi hp hu (fun _ => p))),
      CompleteLimit c ∧
      ∀ τ : ℝ, ∀ hτ : 0 < τ,
        LimitShrinker (scaleMetric τ⁻¹ (inv_pos.mpr hτ) ((limit c).metric (-τ))) κ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop 0))
  have hp (i : ℕ) : 0 < T (i+N) := hN _ (Nat.le_add_left _ _)
  have hu : Tendsto (fun i : ℕ => T (i+N)) atTop atTop :=
    ht.comp (tendsto_add_atTop_nat N)
  have hd := hn.two_le
  let : NeZero n := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  obtain ⟨c,hc⟩ := blowdown h hi hp hu (fun _ => p)
  exact ⟨N,hp,hu,inferInstance,inferInstance,c,hc,fun _ hτ =>
    normalized_slices c p (fun _ => rfl) hn hτ⟩

end Paper
end AncientKRF
end

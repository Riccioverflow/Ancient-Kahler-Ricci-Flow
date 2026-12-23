import KRFRank.Embedded
import KRFRank.CompactModel

/-! # Embedded spheres through all points in the rank-four degeneration -/
noncomputable section
open Bundle Manifold Filter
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
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

open Sphere

variable {d : ℕ} {c : ℝ}


theorem Blowdown.sphere_at_of_drop (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) {t : ℝ} (ht' : t ≤ 0) {y : M}
    (hr : ricciRank (F.S.metric t) y ≤ 4)
    (hn : ¬CompactModel F J κ (ricciRank (F.S.metric t) y)) :
    SphereAt J p := by
  obtain ⟨d,r,hd,hr',h₂,_,_,_,ha⟩ := h.rank_alternative hs
  rw [hr' _ ht'] at hr hn
  have hle : d + 2 ≤ r := ha.resolve_left (fun h => hn h.2)
  exact h.sphere_at hs ((hd P.basepoint).trans (by omega))

/-- At rank at most four, if the compact product has not been obtained,
the complex structure admits a complex embedded sphere through every point. -/
theorem compact_model_or_spheres (hs : F.KappaSolution J κ)
    {t : ℝ} (ht' : t ≤ 0) {y : M} (hr : ricciRank (F.S.metric t) y ≤ 4) :
    CompactModel F J κ (ricciRank (F.S.metric t) y) ∨
      ricciRank (F.S.metric t) y = 4 ∧ ∀ p : M, SphereAt J p := by
  by_cases hm : CompactModel F J κ (ricciRank (F.S.metric t) y)
  · exact Or.inl hm
  let T := fun i : ℕ => (i:ℝ)+1
  have ht (i : ℕ) : 0 < T i := by unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have he (h : ∀ x, ComplexEuclidean F J x) : False := by
    have hz := rank_zero_of_euclidean (h y) ht'
    apply hm
    rw [hz]
    exact compact_model_zero hs ht' y hz
  have hl (p) := (flat_or_blowdown hs p ht hu).resolve_left he
  refine Or.inr ⟨?_,fun p => ?_⟩
  · obtain ⟨_,_,_,_,h⟩ := hl y
    obtain ⟨d,r,_,hr',h₂,_,_,_,ha⟩ := h.rank_alternative hs
    rw [hr' _ ht'] at hr hm ⊢
    have hle := ha.resolve_left (fun h => hm h.2)
    omega
  · obtain ⟨_,_,_,_,h⟩ := hl p
    exact h.sphere_at_of_drop hs ht' hr hm

/-- The noncompact nonflat complex surface case requires no
assumption about the existence of a strictly plurisubharmonic function. -/
theorem spheres_of_noncompact_four (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n = 4)
    (hp : ¬ ∀ x, ComplexEuclidean F J x) (p : M) : SphereAt J p := by
  let T := fun i : ℕ => (i:ℝ)+1
  have ht (i : ℕ) : 0 < T i := by unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨P,_,_,_,h⟩ := (flat_or_blowdown hs p ht hu).resolve_left hp
  obtain ⟨_,_,_,_,_,_,hr,_⟩ := h.small_noncompact hs hn hd.le
  exact h.sphere_at hs (hr P.basepoint)

end Backward
end AncientKRF
end

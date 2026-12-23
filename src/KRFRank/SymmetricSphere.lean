import KRFRank.RoundSphere
import KRFRank.SymmetricMaximum
import KRFRank.CompactExponential

/-! # Dominating spheres on compact symmetric factors and the smaller compact obstruction -/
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

open Sphere.Dolbeault

theorem Product.RicciFactor.immersed_sphere {d : ℕ} [NeZero d] (B : RicciFactor.{u} d κ)
    (h : CompactHermitianSymmetric B.flow B.complex) : ImmersedSphere B.complex := by
  let : CompactSpace B.N := h.1
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 d) 1 B.N := IsManifold.of_le (I := 𝓡 d) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace B.N := Manifold.metrizableSpace (𝓡 d) B.N
  let : T3Space B.N := inferInstance
  let : T2Space (TangentBundle (𝓡 d) B.N) := inferInstance
  obtain ⟨k,hm,p,v,hv⟩ := B.round_maximum h
  obtain ⟨P,he⟩ := completeExp_compact (B.flow.S.metric 0)
  exact hm.immersed he hv

theorem Product.RicciFactor.dominated_sphere {d : ℕ} [NeZero d] (B : RicciFactor.{u} d κ)
    (h : CompactHermitianSymmetric B.flow B.complex) : DominatedSphere B.complex :=
  symmetric_dominated h (B.immersed_sphere h)

theorem Product.RicciFactor.smaller_compact_failure (C : RicciFactor.{u} n κ)
    (hn : ¬ CompactSpace C.N) : ∃ d, 8 ≤ d ∧ d + 2 ≤ n ∧ Even d ∧ CompactFailure.{u} d := by
  obtain ⟨j,_,B,_,hle,_,hn',_,⟨b,hb,hp⟩,_⟩ := C.irreducible_noncompact hn
  obtain ⟨d,a,D,h₄,hd,hev,hc,_,hD⟩ := B.compact_limit_obstruction hn' hb.le (hp b le_rfl)
  let : NeZero d := ⟨by omega⟩
  have hf : CompactFailure.{u} d := by
    refine ⟨a,D,hc,fun he => hD (D.dominated_sphere ?_)⟩
    exact (D.symmetric_iff_parallel (by omega)).mpr (D.solution.classification_iff_parallel_past.mp he)
  exact ⟨d,hf.at_least_eight,hd.trans hle,hev,hf⟩

end AncientKRF
end

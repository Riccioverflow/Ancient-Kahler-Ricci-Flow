import KRFRank.ProductLimit
import KRFSphere.EmbeddedGraph

/-! # An embedded sphere in the ancient flow through the prescribed center -/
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

open Sphere.Dolbeault

/-- A closed C¹ embedding of a two-sphere with complex tangent planes.
The two charts are holomorphic for the model sphere's complex structure.
We do not assume the parametrization of the image is holomorphic. -/
def SphereAt (J : TangentJ (𝓡 n) M) (p : M) : Prop :=
  ∃ (c : ℝ) (C : RicciFactor.{u} 2 c) (a : TwoCharts C.complex) (f : C.N → M),
    CompactHermitianSymmetric C.flow C.complex ∧ Curved (C.flow.S.metric 0) C.complex ∧
    f (a.a 0) = p ∧ ComplexEmbedding (D := EuclideanSpace ℝ (Fin 2)) J f

/-- A rank-two blowdown gives an embedded sphere *in the original manifold*,
at the same basepoint. The given maps are used on the entire compact graph. -/
theorem Blowdown.sphere_at (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) {x : P.M} (hr : ricciRank P.metric x = 2) :
    SphereAt J p := by
  obtain ⟨_,G,d,k,c,C,_,_,_,_,_,_,hr',_,hc,ha,hm⟩ := h.product hs
  have hd : d = 2 := (hr' x).symm.trans hr
  subst d
  obtain ⟨e,hj,_⟩ := hm
  obtain ⟨b,y,hb,hi⟩ := center_product (U := C.complex) (J := B) e hj P.basepoint
  obtain ⟨a,hy⟩ := twoCharts_at ha (by simp) y
  obtain ⟨_,_,D,_,_,hp,hD⟩ := h.comparisons
  have hl : Compared V J D := by
    intro K hK
    filter_upwards [(hD K hK).2] with i hK'
    exact ⟨hK'.1,fun z hz => (hK'.2 z hz).1⟩
  obtain ⟨i,w,h₀,_,_,hw⟩ :=
    (embedded_graph (hs.kahler _ le_rfl).square ha.kahler a h.smooth hl b hi).exists
  refine ⟨c,C,a,fun z => D i (b (z,w z)),(C.surface rfl).1,ha,?_,hw⟩
  change D i (b (a.a 0,w (a.a 0))) = p
  rw [h₀,hy,hb,hp i]

end Backward
end AncientKRF
end

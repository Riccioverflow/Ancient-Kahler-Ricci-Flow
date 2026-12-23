import FullKRF.FactorMaps

/-! # Simultaneous smooth convergence on all compact coordinate boxes -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


open Whole
variable {m : ℕ} {Q : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}

namespace Factorwise
variable (c : Factorwise Q D)

def Agrees (i : ℕ) (j : Fin c.I.k) (x : (c.L j).X) : Prop :=
  let T := mfderiv (𝓡 (c.I.dim j)) (𝓡 (c.leaf i j).d) (c.φ i j) x
  (∀ v w, ((c.conv j).G i).inner x v w = (c.leaf i j).g.inner (c.φ i j x) (T v) (T w)) ∧
  (∀ v, T ((c.conv j).L i x v) = (c.data i).K (c.I.idx i j) (c.φ i j x) (T v))

theorem pull (K : ∀ j, Set (c.L j).X) (hk : ∀ j, IsCompact (K j)) :
    ∀ᶠ i in atTop, ∀ j, ∃ U, IsOpen U ∧ K j ⊆ U ∧ U ⊆ (c.φ i j).source ∧
      ∀ x ∈ U, c.Agrees i j x := by
  refine eventually_all.mpr (fun j => ?_)
  filter_upwards [(c.conv j).pull _ (hk j)] with i hi
  obtain ⟨U,ho,hs,hd,he⟩ := hi
  refine ⟨U,ho,hs,by rw [c.domain]; exact hd,?_⟩
  intro x hx
  exact MarkedFactors.transport_pull (c.marked _) (c.flows _) (c.src i).p (c.I.idx i j)
    (c.I.fixed i j) ((c.conv j).chart i) (x := x) (g := (c.conv j).G i)
    (K := (c.conv j).L i) (he x hx)

theorem onto_of_eq {r d : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin r)) X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [Nonempty X] [CompactSpace X] [T2Space Y] [ConnectedSpace Y]
    (he : d = r) (D : PartialDiffeomorph (𝓡 r) (𝓡 d) X Y ∞) (hs : univ ⊆ D.source) :
    ∃ e : X ≃ₘ⟮𝓡 r,𝓡 d⟯ Y, ⇑e = ⇑D := by
  subst d
  exact Backward.onto_compact D hs

theorem entire :
    ∀ᶠ i in atTop, ∀ j, 0 < (c.L j).scalar →
      (c.φ i j).source = univ ∧ (c.φ i j).target = univ ∧
      (∀ x, c.Agrees i j x) ∧ ∃ e : (c.L j).X ≃ₘ⟮𝓡 (c.I.dim j),𝓡 (c.leaf i j).d⟯ (c.leaf i j).X,
        ⇑e = ⇑(c.φ i j) ∧ e (c.L j).p = c.projection i j (c.src i).p := by
  classical
  let K (j : Fin c.I.k) : Set (c.L j).X := if 0 < (c.L j).scalar then univ else ∅
  have hk (j : Fin c.I.k) : IsCompact (K j) := by
    unfold K
    split
    · rename_i h
      let : CompactSpace (c.L j).X := (c.L j).compact h
      exact isCompact_univ
    · exact isCompact_empty
  filter_upwards [c.pull K hk] with i hi j hj
  let : CompactSpace (c.L j).X := (c.L j).compact hj
  obtain ⟨U,_,hs,hd,he⟩ := hi j
  rw [show K j = univ by exact ite_eq_left hj] at hs
  obtain ⟨e,h⟩ := onto_of_eq (c.I.fixed i j) (c.φ i j) (hs.trans hd)
  refine ⟨eq_univ_of_univ_subset (hs.trans hd),?_,fun x => he x (hs (mem_univ x)),e,h,?_⟩
  · apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change e x ∈ (c.φ i j).target
    rw [h]
    exact (c.φ i j).map_source (hd (hs (mem_univ _)))
  · rw [h]
    exact c.center i j

end Factorwise

end Paper
end AncientKRF
end

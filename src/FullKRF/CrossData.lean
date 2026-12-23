import FullKRF.CrossRigid
import KRFRank.IsometryData

/-! # First order data of isometries from a source manifold into a target -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]


namespace Paper.Cross
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] {k : SmoothRiemannianMetric (𝓡 n) N}
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}

open Filter TopologicalSpace
open scoped Topology

variable {U : Set M} {a b : M → N}



open Continuation
local notation "Lin" => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
variable {u v : M → N × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}


def data (a : M → N) (x : M) : N × (Lin) := (a x,mfderiv I I a x)

def mapOf (u : M → N × (Lin)) (x : M) : N := (u x).1

def IsData (g : SmoothRiemannianMetric (𝓡 n) M) (k : SmoothRiemannianMetric (𝓡 n) N) (x : M) (u : M → N × (Lin)) : Prop :=
  ∀ᶠ y in 𝓝 x, IsoAt g k y (mapOf u) ∧ data (mapOf u) y = u y

omit [T2Space M] [T2Space N] in
theorem data_valid (ha : ∀ᶠ x in 𝓝 p, IsoAt g k x a) : IsData g k p (data a) :=
  ha.mono fun _ hx => ⟨hx,rfl⟩

omit [T2Space M] [T2Space N] in
theorem IsoAt.congr (hb : IsoAt g k p b) (he : a =ᶠ[𝓝 p] b) : IsoAt g k p a := by
  refine ⟨DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
    he hb.1,?_⟩
  intro z w
  let q (y : N) (D : Lin) := k.inner y (D z) (D w)
  have hd : (mfderiv I I a p : Lin) = mfderiv I I b p := he.mfderiv_eq
  change g.inner p z w = q (a p) (mfderiv I I a p)
  rw [hd,he.self_of_nhds]
  exact hb.2 z w

omit [T2Space M] [T2Space N] [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N] in
theorem data_eq (he : a =ᶠ[𝓝 p] b) : data (n := n) a p = data b p :=
  Prod.ext he.self_of_nhds he.mfderiv_eq

theorem data_rigid (ho : IsOpen U) (hc : IsPreconnected U)
    (hu : Branch (IsData g k) U u) (hv : Branch (IsData g k) U v)
    (hp : p ∈ U) (he : u p = v p) : EqOn u v U := by
  have ha (x) (hx : x ∈ U) := (hu x hx).self_of_nhds
  have hb (x) (hx : x ∈ U) := (hv x hx).self_of_nhds
  have h := (ha p hp).2.trans (he.trans (hb p hp).2.symm)
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have eq := rigid_open ho hc hp (fun x hx => (ha x hx).1) (fun x hx => (hb x hx).1)
    h₁ h₂
  intro x hx
  have e : mapOf u =ᶠ[𝓝 x] mapOf v := Filter.eventually_of_mem (ho.mem_nhds hx)
    (fun _ hy => eq hy)
  exact (ha x hx).2.symm.trans ((data_eq (n := n) e).trans (hb x hx).2)

theorem data_unique (hu : IsData g k p u) (hv : IsData g k p v) (he : u p = v p) :
    u =ᶠ[𝓝 p] v := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  have hw : ∀ᶠ y in 𝓝 p, IsData g k y u ∧ IsData g k y v :=
    (eventually_eventually_nhds.mpr hu).and (eventually_eventually_nhds.mpr hv)
  obtain ⟨W,⟨ho,hp,hc⟩,hs⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp hw
  have e := data_rigid (g := g) ho hc.isConnected.isPreconnected
    (fun _ hy => (hs hy).1) (fun _ hy => (hs hy).2) hp he
  exact Filter.eventually_of_mem (ho.mem_nhds hp) (fun _ hy => e hy)

end Paper.Cross
end AncientKRF
end

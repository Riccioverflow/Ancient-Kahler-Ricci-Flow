import FullKRF.CrossData

/-! # Continuation into a second manifold from a single initial germ -/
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


/-- A connected open neighborhood of each point works for every germ
based anywhere in that neighborhood, with arbitrary target point. -/
def ExtendsLocally (g : SmoothRiemannianMetric (𝓡 n) M) (k : SmoothRiemannianMetric (𝓡 n) N) : Prop :=
  ∀ x : M, ∃ U : Set M, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
    ∀ y ∈ U, ∀ a : M → N, (∀ᶠ z in 𝓝 y, IsoAt g k z a) →
      ∃ b, (∀ z ∈ U, IsoAt g k z b) ∧ data (n := n) b y = data a y

theorem ExtendsLocally.system [PreconnectedSpace M] (h : ExtendsLocally g k)
    (ha : ∀ᶠ x in 𝓝 p, IsoAt g k x a) : System (IsData g k) := by
  constructor
  · let S : Set M := {x | ∃ a : M → N, ∀ᶠ z in 𝓝 x, IsoAt g k z a}
    have ho : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      rintro x ⟨b,hb⟩
      exact (eventually_eventually_nhds.mpr hb).mono fun y hy => ⟨b,hy⟩
    have hc : IsClosed S := by
      apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨U,hx',hu,_,he⟩ := h x
      apply mem_of_superset (hu.mem_nhds hx')
      rintro y hy ⟨b,hb⟩
      obtain ⟨c,hc,_⟩ := he y hy b hb
      exact hx ⟨c,eventually_of_mem (hu.mem_nhds hx') hc⟩
    have hall := IsClopen.eq_univ (s := S) ⟨hc,ho⟩ ⟨p,a,ha⟩
    intro x
    obtain ⟨b,hb⟩ : x ∈ S := hall.symm ▸ mem_univ x
    exact ⟨data b,data_valid hb⟩
  · intro x f hf
    exact eventually_eventually_nhds.mpr hf
  · exact fun ha hb h' => data_unique ha hb h'
  intro x
  obtain ⟨U,hx,ho,hc,he⟩ := h x
  refine ⟨U,hx,ho,?_,fun _ _ ha hb _ hy e => data_rigid ho hc ha hb hy e⟩
  intro y hy u hu
  obtain ⟨a,ha,hv⟩ := he y hy (mapOf u) (hu.mono fun _ hz => hz.1)
  exact ⟨data a,fun z hz => data_valid (eventually_of_mem (ho.mem_nhds hz)
    (fun _ hw => ha _ hw)),hv.trans hu.self_of_nhds.2⟩

theorem ExtendsLocally.global [SimplyConnectedSpace M] (h : ExtendsLocally g k)
    (ha : ∀ᶠ x in 𝓝 p, IsoAt g k x a) :
    ∃ b, (∀ x, IsoAt g k x b) ∧ data (n := n) b p = data a p := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨f,hp,hf⟩ := (h.system ha).global (data_valid ha)
  have aux (x : M) : IsoAt g k x (mapOf f) ∧ data (mapOf f) x = f x := by
    obtain ⟨u,hu,he⟩ := hf x
    have hv : mapOf f =ᶠ[𝓝 x] mapOf u := he.mono fun _ h' => congrArg Prod.fst h'
    obtain ⟨hi,hd⟩ := hu.self_of_nhds
    exact ⟨hi.congr hv,(data_eq (n := n) hv).trans (hd.trans he.self_of_nhds.symm)⟩
  exact ⟨mapOf f,fun x => (aux x).1,(aux p).2.trans hp⟩

end Paper.Cross
end AncientKRF
end

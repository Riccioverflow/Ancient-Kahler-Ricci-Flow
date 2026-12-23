import FullKRF.LeafTube
import FullKRF.TopGenerator

/-! # Leaf inclusion maps are homotopic inside the large tube -/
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

open DifferentialGeometry.Topology

namespace LeafProduct
omit [SigmaCompactSpace M] [T2Space M]
variable (P : LeafProduct G) {p q z : M} {r R D : ℝ} {U : Set M}

def leafIn (q : M) (hq : ∀ x, P.leaf q x ∈ U) : ContinuousMap P.X U :=
  ⟨fun x => ⟨P.leaf q x,hq x⟩,P.leaf q |>.continuous |>.subtype_mk _⟩

theorem contains (hs : P.Small D) (hd : 0 ≤ D) (hr : 0 < r) (hb : r + D < R)
    (hu : riemannianBallOf G p R ⊆ U) (hq : q ∈ riemannianBallOf G p r) :
    ∀ x, P.leaf q x ∈ U := by
  intro x
  apply hu
  apply lt_of_le_of_lt (riemannianEDistOf_triangle G p q (P.leaf q x))
  rw [P.leaf_dist]
  change riemannianEDistOf G p q < _ at hq
  apply lt_of_le_of_lt (add_le_add hq.le (hs _ _))
  rw [← ENNReal.ofReal_add hr.le hd]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hb

theorem homotopy (hs : P.Small D) (hd : 0 ≤ D) (hr : 0 < r) (hb : r+D < R)
    (hu : riemannianBallOf G p R ⊆ U)
    (hq : q ∈ riemannianBallOf G p r) (hz : z ∈ riemannianBallOf G p r) :
    (P.leafIn q (P.contains hs hd hr hb hu hq)).Homotopic
      (P.leafIn z (P.contains hs hd hr hb hu hz)) := by
  obtain ⟨γ,hγ⟩ := (isPathConnected_riemannianBallOf G p hr).joinedIn q hq z hz
  refine ⟨{
    toFun := fun w => ⟨P.leaf (γ w.1) w.2,P.contains hs hd hr hb hu (hγ w.1) w.2⟩
    continuous_toFun := Continuous.subtype_mk (P.e.continuous.comp
      (continuous_snd.prodMk (continuous_snd.comp
        (P.e.symm.continuous.comp (γ.continuous.comp continuous_fst))))) _
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    exact congrArg (fun a => P.leaf a x) γ.source
  · intro x
    apply Subtype.ext
    exact congrArg (fun a => P.leaf a x) γ.target

/-- Equality of maps in every degree transports the class of either
orientation, in particular the class for the fixed complex orientation. -/
def Homologous (q z : M) (U : Set M) : Prop :=
  ∃ (hq : ∀ x, P.leaf q x ∈ U) (hz : ∀ x, P.leaf z x ∈ U),
    (P.leafIn q hq).Homotopic (P.leafIn z hz) ∧
    ∀ i : ℕ, integralSingularHomologyMap i (P.leafIn q hq) =
      integralSingularHomologyMap i (P.leafIn z hz)

theorem leaves_in_ball (hs : P.Small D) (hd : 0 ≤ D) (hr : 0 < r) (hb : r+D < R)
    (hu : riemannianBallOf G p R ⊆ U)
    (hq : q ∈ riemannianBallOf G p r) (hz : z ∈ riemannianBallOf G p r) :
    P.Homologous q z U := by
  have h := P.homotopy hs hd hr hb hu hq hz
  exact ⟨_,_,h,fun i => integralSingularHomologyMap_homotopic i h⟩

end LeafProduct

end Paper
end AncientKRF
end

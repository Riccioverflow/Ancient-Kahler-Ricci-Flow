import KRFRank.SlowPoint
import KRFRank.FixedSeparation

/-! # Propagating the maximal angular speed across the fixed component -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable [CompactSpace M] [ConnectedSpace M]
variable {hk : IsKahler g J} {t : ℝ} {x : M}
variable {r : ℝ}

theorem AtSpeed.propagate (hp : AtSpeed g f r p) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x)
    (hf : ∃ x y, f x ≠ f y) (hr : 0 < r) (hmax : SpeedBound g f r)
    (hA : (action hk f (2*Real.pi/r) : M → M) ≠ id)
    (hx : x ∈ fixedComponent (action hk f (2*Real.pi/r)) p)
    (hx' : gradFun g f x = 0) : AtSpeed g f r x := by
  let A := action hk f (2*Real.pi/r)
  let B := {x | AtSpeed g f r x}
  have hne : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  have hi (y : M) (hy : y ∈ B) : Soliton.isolated g f y :=
    AtSpeed.isolated hy hc hs hf hA
  have hfin : B.Finite := (isolated_finite hc hk hs).subset hi
  have hpc : IsPreconnected (fixedComponent A p) := isPreconnected_connectedComponentIn
  refine exclude_slow_part hpc (critical_compact hk f).isClosed hfin
    (fixed_mem (action_fixed hk hp.1 _)) hp (fun y hy => (hi y hy).2) ?_ x hx hx'
  intro y _ hy hy'
  filter_upwards [slow_neighborhood hc hs hk (hb y) hy hr hmax hy'] with z hz
  exact fun h => hz (fixed_apply h)

theorem AtSpeed.separated (hp : AtSpeed g f r p)
    (hs : gradientRicciSoliton g f 1) (hf : ∃ x y, f x ≠ f y)
    (hA : (action hk f (2*Real.pi/r) : M → M) ≠ id) (hw : WeightFrame g p e a b) :
    speed a b = r ∧ Soliton.separated a b := by
  obtain ⟨hp,e',c,d,hw',he⟩ := hp
  have hr : speed a b = r := by rw [(hw.unique hw').1,(hw.unique hw').2,he]
  refine ⟨hr,Classical.byContradiction ?_⟩
  intro h
  apply hA
  rw [← hr]
  exact (hw.return_iff hk hs hf hp).mpr h

end AncientKRF.Soliton
end

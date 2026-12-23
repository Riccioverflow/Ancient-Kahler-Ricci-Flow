import KRFProduct.Combine
import KRFProduct.Alternative

/-! # A common flat plane compatible with the given complex structure. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open DifferentialGeometry.Topology.Morse
namespace AncientKRF.Product
set_option maxHeartbeats 1200000
universe u

local notation "R" => 𝓘(ℝ,ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

structure PlaneSplit (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ,E) M)
    (J : TangentJ 𝓘(ℝ,E) M) (d : ℕ) where
  N : Type u
  [topology : TopologicalSpace N]
  [charted : ChartedSpace (MorseModel d) N]
  [smooth : IsManifold 𝓘(ℝ,MorseModel d) ∞ N]
  [t2 : T2Space N]
  [sigma : SigmaCompactSpace N]
  [simply : SimplyConnectedSpace N]
  h : ℝ → SmoothRiemannianMetric 𝓘(ℝ,MorseModel d) N
  F : Diffeomorph ((𝓘(ℝ,MorseModel d).prod R).prod R) 𝓘(ℝ,E) ((N × ℝ) × ℝ) M ∞
  complete : ∀ t, RiemannianMetricComplete (h t)
  iso : ∀ t, pullbackMetricCross (g t) F =
    ((h t).prod (euclideanMetric (E := ℝ))).prod (euclideanMetric (E := ℝ))
  rotate : ∀ p, J (F p)
      (mfderiv ((𝓘(ℝ,MorseModel d).prod R).prod R) 𝓘(ℝ,E) F p ((0,0),1)) =
      mfderiv ((𝓘(ℝ,MorseModel d).prod R).prod R) 𝓘(ℝ,E) F p ((0,1),0)

omit [T2Space M] in
theorem unit_nontrivial [Nonempty M] {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ,E) M}
    {X : SmoothField 𝓘(ℝ,E) M} (u : CommonUnit g X) : Nontrivial E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hn : X x ≠ 0 := by
    intro a
    have h := u.unit x
    rw [a,map_zero] at h
    exact zero_ne_one h
  exact ⟨X x,0,hn⟩

attribute [local instance] LineSplit.topology LineSplit.charted LineSplit.smooth
  LineSplit.t2 LineSplit.sigma LineSplit.simply

theorem split_pair {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ,E) M}
    {X Y : SmoothField 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}
    {m : ℕ} (L : LineSplit g X m) (hy : CommonUnit g Y)
    (rot : ∀ x, Y x = J x (X x)) (orth : ∀ x, (g 0).inner x (X x) (Y x) = 0) :
    ∃ d : ℕ, m = d + 1 ∧ Nonempty (PlaneSplit g J d) := by
  obtain ⟨Z,u,up⟩ := descend L.F L.iso L.vertical hy orth
  have : Nontrivial (MorseModel m) := unit_nontrivial u
  have hp : 0 < Module.finrank ℝ (MorseModel m) := Module.finrank_pos
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨T⟩ := split_line u L.complete hd
  refine ⟨d, by simpa [MorseModel] using hd,
    ⟨⟨T.N,T.h,combine L.F T.F,T.complete,fun t => combine_iso _ _ (L.iso t) (T.iso t),?_⟩⟩⟩
  intro p
  rw [combine_deriv L.F T.F p (0,0) 1, combine_deriv L.F T.F p (0,1) 0]
  have a := T.vertical p.1.1 p.1.2 0
  rw [zero_smul] at a
  have b := T.vertical p.1.1 p.1.2 1
  rw [one_smul] at b
  rw [a,b]
  have v := L.vertical (T.F p.1) p.2 1
  rw [one_smul] at v
  exact (congrArg (J (combine L.F T.F p)) v).trans
    ((up (T.F p.1,p.2)).trans (rot _)).symm

end AncientKRF.Product

import KRFRank.PastControl

/-! # First contact for the paired Harnack tests at negative times -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Past
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)
variable [SigmaCompactSpace M]

open Jets
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)

variable {a b t ε L C c K : ℝ} {ρ φ : ℝ → M → ℝ}

theorem geometric_strict (h : DataOnPast S J) (ht0 : t < 0)
    (s : TestSystem.Slab E (system h a) ρ ε L a b C)
    (hc : EnergyBound S C) (hk : 0 ≤ K) (hl : 27*(N:ℝ)*C+2*C < L-K)
    (ht : t ∈ Set.Ioc a b) (x : M) (w z : TangentSpace I x)
    (touch : (system h a).FirstTouch ρ ε L a t x w z) :
    ∃ e : Module.Basis Idx ℝ (TangentSpace I x),
      (∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ r : ℝ, -K * ρ t x ≤ r →
        0 < reactionAt S (clock a t) x e w z + reactionAt S (clock a t) x e (J x w) z +
          weightHeat ε L a t (ρ t x) r ((S.metric t).inner x z z)
            (jetEnergy (S.metric t) x e (t-a)) := by
  obtain ⟨e,he,hh⟩ := hc t x (t-a)
  refine ⟨e,he,?_⟩
  intro r hr
  have ht' : (clock a t).time ∈ (RealTimeInterval.infiniteClosed 0 0 le_rfl).regular := ht0
  rw [reactionAt_eq S (clock a t) h.solution ht' (h.kahler t),
      reactionAt_eq S (clock a t) h.solution ht' (h.kahler t)]
  have hl' : 27 * (Fintype.card Idx : ℝ) * C + 2*C < L-K := by
    simpa only [Fintype.card_fin] using hl
  exact s.strict ht touch (system_compatible h a t x) e he (frame_skew (h.kahler t) x e he)
    (frame_represents _ x e he w) (frame_represents _ x e he (J x w))
    (frame_represents _ x e he z) hh hk hr hl'

theorem combined_eq (h : DataOnPast S J) (ε L a : ℝ) (ρ : ℝ → M → ℝ)
    {A B C : ℝ → TF 1} (hr : ∀ r, Rot J (A r) (C r)) {t : ℝ} (ht : a < t) (ht0 : t < 0) (x : M) :
    combined S ε L a ρ A B C t x =
      (system h a).test ρ ε L a t x (up (S.metric t) (A t) x) (up (S.metric t) (B t) x) := by
  have eq (F : ℝ → TF 1) : value S a F B t x =
      (blocks S (clock a t) (h.kahler t) x).test
        (up (S.metric t) (F t) x) (up (S.metric t) (B t) x) := by
    have j := value_test h.solution (clock a t) ht0 (h.kahler t) x F B
    rw [clock_origin ht] at j
    exact j
  rw [combined,eq,eq,up_turn (h.kahler t) (hr t),weightValue,length_eq,length_eq]
  rfl

omit [BoundarylessManifold I M] in
theorem scalar_jet (h : DataOnPast S J) {a t : ℝ} (ht : a < t) (ht0 : t < 0)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0)
    {w v : TangentSpace I x} {A B : ℝ → TF 1}
    (k : Adapted (S.metric t) x t (t-a) w v A B) :
    ScalarJet S t x (value S a A B) (reactionAt S (clock a t) x e w v) := by
  have k' : Adapted (S.metric t) x t (clock a t).elapsed w v A B := by
    rwa [clock_elapsed ht]
  have m := k'.equation h.solution (clock a t) ht0 x e he
  rw [clock_origin ht] at m
  exact ⟨regular_value _ _ _ _ _ _,m⟩

theorem combined_jet (h : DataOnPast S J) {a t : ℝ} (ht : a < t) (ht0 : t < 0)
    (x : M) (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0)
    {w v : TangentSpace I x} {A B C : ℝ → TF 1}
    (k : Adapted (S.metric t) x t (t-a) w v A B)
    (k' : Adapted (S.metric t) x t (t-a) (J x w) v C B) (hw : (S.metric t).inner x w w = 1)
    (ε L : ℝ) {ρ : ℝ → M → ℝ} {r : ℝ} (hr : ScalarJet S t x ρ r) :
    ScalarJet S t x (combined S ε L a ρ A B C)
      (reactionAt S (clock a t) x e w v + reactionAt S (clock a t) x e (J x w) v +
        weightHeat ε L a t (ρ t x) r ((S.metric t).inner x v v)
          (jetEnergy (S.metric t) x e (t-a))) :=
  ((scalar_jet h ht ht0 x e he k).add (scalar_jet h ht ht0 x e he k')).add
    (k.weight h.solution ht0 ht x e he hw ε L hr)

theorem dominates (h : DataOnPast S J) (he : 0 < ε) (ht : a < t) (ht0 : t < 0)
    (x : M) (hφ : ρ t x ≤ φ t x)
    {A B C : ℝ → TF 1} (hr : ∀ r, Rot J (A r) (C r))
    (hn : ∀ w z, 0 ≤ (system h a).test ρ ε L a t x w z) :
    0 ≤ combined S ε L a φ A B C t x := by
  rw [combined_eq h ε L a φ hr ht ht0]
  let w := up (S.metric t) (A t) x
  let z := up (S.metric t) (B t) x
  refine (hn w z).trans ?_
  have hδ : 0 ≤ deltaFactor ε L a t := by unfold deltaFactor psi; positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hφ hδ) le_rfl)
    (((system h a).euclidean t x).nonneg w))

theorem excludes (h : DataOnPast S J) (ht0 : t < 0)
    (s : TestSystem.Slab E (system h a) ρ ε L a b c)
    (hc : EnergyBound S c) (hk : 0 ≤ K)
    (hl : 27 * (Module.finrank ℝ E : ℝ) * c + 2*c < L-K)
    (ht : t ∈ Ioc a b) (x : M) (w v : TangentSpace I x)
    (hs : Support S ρ K t x φ) :
    ¬ (system h a).FirstTouch ρ ε L a t x w v := by
  intro touch
  obtain ⟨e,he,hh⟩ := geometric_strict h ht0 s hc hk hl ht x w v touch
  obtain ⟨A,B,C,k,k',hr⟩ := paired_jets (h.kahler t) x t (t-a) w v
  have j := combined_jet h ht.1 ht0 x e he k k' touch.1 ε L hs.jet
  have pos := hh _ hs.lower
  rw [hs.eq] at j
  apply pos.not_ge
  apply j.minimum
  · rw [combined_eq h ε L a φ hr ht.1 ht0,up_unique _ _ _ w k.left,up_unique _ _ _ v k.right,
      TestSystem.test,hs.eq]
    exact touch.2.1.zero
  · filter_upwards [hs.spatial] with y hy
    exact dominates h s.he ht.1 ht0 y hy hr (touch.2.2 t ⟨ht.1,le_rfl⟩ y)
  · filter_upwards [hs.past,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with r hy hrt har
    exact dominates h s.he har (lt_trans hrt ht0) x hy hr (touch.2.2 r ⟨har,le_of_lt hrt⟩ x)

end Harnack.Past
end AncientKRF
end

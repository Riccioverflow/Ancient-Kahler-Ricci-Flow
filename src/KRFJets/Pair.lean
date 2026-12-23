import KRFJets.Penalty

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

namespace Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)

def combined (S : SolutionFamily (I := I) (M := M)) (ε L a : ℝ) (ρ : ℝ → M → ℝ)
    (A B C : ℝ → TF 1) (t : ℝ) (x : M) : ℝ :=
  value S a A B t x + value S a C B t x + weightValue S ε L a ρ A B t x

variable [SigmaCompactSpace M]

theorem combined_eq (h : EternalKappaSolution S J κ) (ε L a : ℝ) (ρ : ℝ → M → ℝ)
    {A B C : ℝ → TF 1} (hr : ∀ r, Rot J (A r) (C r)) {t : ℝ} (ht : a < t) (x : M) :
    combined S ε L a ρ A B C t x =
      (system h a).test ρ ε L a t x (up (S.metric t) (A t) x) (up (S.metric t) (B t) x) := by
  have eq (F : ℝ → TF 1) : value S a F B t x =
      (blocks S (clock a t) (h.kahler t) x).test
        (up (S.metric t) (F t) x) (up (S.metric t) (B t) x) := by
    have j := value_test h.solution (clock a t) (Set.mem_univ _) (h.kahler t) x F B
    rw [clock_origin ht] at j
    exact j
  rw [combined,eq,eq,up_turn (h.kahler t) (hr t),weightValue,length_eq,length_eq]
  rfl

omit [BoundarylessManifold I M] in
theorem Adapted.scalar (h : EternalKappaSolution S J κ) {a t : ℝ} (ht : a < t)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0)
    {w v : TangentSpace I x} {A B : ℝ → TF 1}
    (k : Adapted (S.metric t) x t (t-a) w v A B) :
    ScalarJet S t x (value S a A B) (reactionAt S (clock a t) x e w v) := by
  have k' : Adapted (S.metric t) x t (clock a t).elapsed w v A B := by
    rwa [clock_elapsed ht]
  have m := k'.equation h.solution (clock a t) (Set.mem_univ _) x e he
  rw [clock_origin ht] at m
  exact ⟨regular_value _ _ _ _ _ _,m⟩

theorem combined_jet (h : EternalKappaSolution S J κ) {a t : ℝ} (ht : a < t)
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
  ((k.scalar h ht x e he).add (k'.scalar h ht x e he)).add
    (k.weight h.solution (Set.mem_univ _) ht x e he hw ε L hr)

end Harnack.Jets
end AncientKRF

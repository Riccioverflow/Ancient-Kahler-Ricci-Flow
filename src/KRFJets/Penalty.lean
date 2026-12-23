import KRFJets.Calculus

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

def weightValue (S : SolutionFamily (I := I) (M := M)) (ε L a : ℝ) (ρ : ℝ → M → ℝ)
    (A B : ℝ → TF 1) (t : ℝ) (x : M) : ℝ :=
  (deltaFactor ε L a t * ρ t x + psi ε L a t * lengthSq S B t x) * lengthSq S A t x

omit [I.Boundaryless] in
theorem Adapted.weight {D : RealTimeInterval} (hs : IsSolutionOn S D)
    {a t : ℝ} (ht : t ∈ D.regular) (h0 : a < t) (x : M)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0)
    {w v : TangentSpace I x} {A B : ℝ → TF 1}
    (k : Adapted (S.metric t) x t (t-a) w v A B) (hw : (S.metric t).inner x w w = 1)
    (ε L : ℝ) {ρ : ℝ → M → ℝ} {r : ℝ} (hr : ScalarJet S t x ρ r) :
    ScalarJet S t x (weightValue S ε L a ρ A B)
      (weightHeat ε L a t (ρ t x) r ((S.metric t).inner x v v)
        (jetEnergy (S.metric t) x e (t-a))) := by
  have ha := k.moveA.norm hs (clock a t) ht x e he
  have hb := k.moveB.norm hs (clock a t) ht x e he
  have ea : lengthSq S A t x = 1 := by
    rw [length_eq,up_unique _ _ _ w k.left,hw]
  have eb : lengthSq S B t x = (S.metric t).inner x v v := by
    rw [length_eq,up_unique _ _ _ v k.right]
  have na : ScalarJet S t x (lengthSq S A)
      (2 * (1/(t-a)) * lengthSq S A t x - 2 * energy (S.metric t) (A t) x e) :=
    ⟨regular_length _ _ _ _,ha⟩
  have nb : ScalarJet S t x (lengthSq S B)
      (2 * -(1/(t-a)) * lengthSq S B t x - 2 * energy (S.metric t) (B t) x e) :=
    ⟨regular_length _ _ _ _,hb⟩
  have p := ((hr.weight _ (deltaFactor_deriv ε L a t h0)).add
    (nb.weight _ (psi_deriv ε L a t))).mul na (gradient_length S t x _ k.flat)
  rw [ea,eb,energy_flat _ _ _ _ k.flat,k.bend.energy_eq _ _ e he] at p
  convert p using 1
  · rfl
  unfold weightHeat deltaHeat
  ring

end Harnack.Jets
end AncientKRF

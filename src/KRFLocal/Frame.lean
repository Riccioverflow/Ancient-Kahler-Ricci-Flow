import KRFLocal.Slot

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

namespace Harnack.Local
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
open Set Filter Jets
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}

local notation "Idx" => Fin (Module.finrank ℝ E)

def basisMap (V : Idx → VF I M) (x : M) : E →ₗ[ℝ] TangentSpace I x :=
  (Module.finBasis ℝ E).constr ℝ (fun i => V i x)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem basis_slot (V : Idx → VF I M) (b : P → M) {u : P → E} (hu : ContinuousAt u z) :
    Slot I z b (fun q => basisMap V (b q) (u q)) := by
  intro L h
  let c := Module.finBasis ℝ E
  have eq (q : P) : L q (basisMap V (b q) (u q)) =
      ∑ i, c.coord i (u q) * L q (V i (b q)) := by
    simp only [basisMap,Module.Basis.constr_apply_fintype,map_sum,map_smul,smul_eq_mul,
      Module.Basis.coord_apply,Module.Basis.equivFun_apply,c]
  simp only [eq]
  refine tendsto_finsetSum _ ?_
  intro i _
  exact ((c.coord i).continuous_of_finiteDimensional.continuousAt.comp hu).mul (h (V i))

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem basis_near (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ V : Idx → VF I M, ∀ᶠ y in 𝓝 x, Function.Bijective (basisMap V y) := by
  let c := Module.finBasis ℝ E
  let d := smoothOrthoFrameBasis g x
  choose V hv using fun i => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (d i)
  obtain ⟨f,hf⟩ := DifferentialGeometry.Geometry.Bundle.VectorBundle.exists_basis_family_eventually_eq_of_frame_at
    (Module.finrank ℝ E) x d (fun i y => V i y) hv (fun i =>
      (V i).contMDiff.contMDiffAt.of_le (by simp))
  refine ⟨V,?_⟩
  filter_upwards [hf] with y hy
  let l := c.equiv (f y) (Equiv.refl _)
  have e : basisMap V y = l.toLinearMap := by
    apply c.ext
    intro i
    rw [basisMap,Module.Basis.constr_basis]
    change V i y = c.equiv (f y) (Equiv.refl _) (c i)
    rw [Module.Basis.equiv_apply,Equiv.refl_apply,hy]
  rw [e]
  exact l.bijective

end Harnack.Local
end AncientKRF

import FullKRF.TensorTopology
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Strict first order expansions of bilinear expressions at the origin -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : Operator V} {e : Module.Basis ι ℝ V} {c : ℝ}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : P → V} {g g' : P → W} {x : V} {y : W}

def Expansion (f : P → W) (x : W) (d : P → W) : Prop :=
  f 0 = x ∧ ∃ L : P →L[ℝ] W, HasStrictFDerivAt f L 0 ∧ ∀ t, L t = d t

theorem Expansion.bilinear [FiniteDimensional ℝ W] (hf : Expansion f x f')
    (hg : Expansion g y g') (D : V →ₗ[ℝ] W →ₗ[ℝ] Z) :
    Expansion (fun t => D (f t) (g t)) (D x y) (fun t => D (f' t) y + D x (g' t)) := by
  obtain ⟨h₁,L,hL,dL⟩ := hf
  obtain ⟨h₂,M,hM,dM⟩ := hg
  refine ⟨by simp only [h₁,h₂],_,D.toContinuousBilinearMap.hasStrictFDerivAt_of_bilinear hL hM,?_⟩
  intro t
  change D (f 0) (M t) + D (L t) (g 0) = _
  rw [h₁,h₂,dM,dL,add_comm]

theorem Expansion.linear (hf : Expansion g y g') [FiniteDimensional ℝ W] (D : W →ₗ[ℝ] Z) :
    Expansion (fun t => D (g t)) (D y) (fun t => D (g' t)) := by
  obtain ⟨h,M,hM,dM⟩ := hf
  refine ⟨by simp only [h],_,(D.toContinuousLinearMap.hasStrictFDerivAt).comp 0 hM,?_⟩
  exact fun t => congrArg D (dM t)

theorem expansion_affine (x : W) (L : V →ₗ[ℝ] W) :
    Expansion (fun z => x + L z) x L := by
  refine ⟨by simp only [map_zero,add_zero],L.toContinuousLinearMap,?_,fun t => rfl⟩
  exact L.toContinuousLinearMap.hasStrictFDerivAt.const_add x

end Rigidity

end Paper
end AncientKRF
end

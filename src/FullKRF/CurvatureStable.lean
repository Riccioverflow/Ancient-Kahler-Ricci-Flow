import FullKRF.FullStabilizer
import FullKRF.ComplexCentralizer

/-! # Curvature-invariant subspaces are complex in the nonzero Einstein symmetric case -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


def Stable (R : Operator V) (W : Submodule ℝ V) : Prop :=
  ∀ x y v, v ∈ W → R x y v ∈ W

def Simple (R : Operator V) : Prop :=
  ∀ W : Submodule ℝ V, Stable R W → W = ⊥ ∨ W = ⊤

theorem Stable.span {W : Submodule ℝ V} (h : Stable R W) (ha : A ∈ CurvatureTrace.span R)
    {v : V} (hv : v ∈ W) : A v ∈ W := by
  refine Submodule.span_induction (p := fun C _ => C v ∈ W) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨x,y,rfl⟩
    exact h _ _ _ hv
  · exact W.zero_mem
  · exact fun _ _ _ _ hx hy => W.add_mem hx hy
  · exact fun a _ _ hx => W.smul_mem a hx

theorem SymmetricData.stable_complex [FiniteDimensional ℝ V] [DecidableEq ι]
    {c : ℝ} (h : SymmetricData B R c) (hc : c ≠ 0)
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (ha : ParallelJ B R A)
    {W : Submodule ℝ V} (hw : Stable R W) :
    ∀ v ∈ W, A v ∈ W :=
  fun _ hv => hw.span (h.stabilizer hc e he hp ha.skew ha.fixes) hv

end Rigidity

end Paper
end AncientKRF
end

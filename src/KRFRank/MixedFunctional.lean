import KRFRank.HorizontalPairs
import KRFRank.ChartCost

/-! # Uniform control of horizontal differentials in chart coordinates -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TP" => TangentPair I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentPair I M)} {m : ℝ}


omit [BoundarylessManifold I M] [I.Boundaryless] [CompleteSpace E]

def mixedFunctional (g : SmoothRiemannianMetric I M) (B : B₂) (x : M) (p : TP) : E →ₗ[ℝ] ℝ := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let f := e.symmL ℝ p.proj
  let A := metricNabla0S g B p.proj
  let z := vec3 (I := I) (0 : TangentSpace I p.proj) p.left p.right
  have h (u : TangentSpace I p.proj) :
      Function.update z 0 u = vec3 (I := I) u p.left p.right := by
    funext j; fin_cases j <;> rfl
  refine { toFun := fun v => A (vec3 (f v) p.left p.right)
           map_add' := ?_, map_smul' := ?_ }
  · intro v w
    simpa only [h,map_add] using A.map_update_add z 0 (f v) (f w)
  intro r v
  simpa only [h,map_smul,smul_eq_mul,RingHom.id_apply] using A.map_update_smul z 0 r (f v)

theorem mixedFunctional_extension (g : SmoothRiemannianMetric I M) (B : B₂) (x : M) :
    ∃ D : TP × E → ℝ, Continuous D ∧
      ∀ᶠ y in 𝓝 x, ∀ u t : TangentSpace I y, ∀ v : E,
        D (⟨y,u,t⟩,v) = mixedFunctional g B x ⟨y,u,t⟩ v := by
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let W (i : Fin Rk) := tangentConstInChart (I := I) x (b i)
  have hW (i : Fin Rk) : ∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞ (T% (W i)) y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hc := tangentConstInChart_contMDiffOn_baseSet (n := ∞) (I := I) x (b i)
    exact hc.contMDiffAt (e.open_baseSet.mem_nhds hy)
  choose V hV using fun i => Flat.localize (hW i)
  let D (p : TP × E) := ∑ i, b.coord i p.2 *
    metricNabla0S g B p.1.proj (vec3 (V i p.1.proj) p.1.left p.1.right)
  refine ⟨D,continuous_finsetSum _ (fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.comp continuous_snd).mul
      ((continuous_mixed_derivative g B (V i)).comp continuous_fst)),?_⟩
  filter_upwards [eventually_all.mpr hV] with y hy
  intro u t v
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  change b.coord i v * metricNabla0S g B y (vec3 (V i y) u t) = _
  rw [hy i,Module.Basis.coord_apply]
  rfl


end AncientKRF.TwoPlanes
end

import KRFRank.HamMoment
import KRFRank.LevelTrace

/-! # Critical levels counted with Hessian nullity have total multiplicity above half the real dimension -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯

variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ,E) x)}
  {d : Fin (Module.finrank ℝ E) → ℝ}

open HomBundle HomBundle.General
local notation "lc" => leviCivitaConnection g
local notation "Dg" => homBundleCovariantDerivativeGen I₁ M E V E V lc lc
variable {u v w : TangentSpace 𝓘(ℝ,E) x}


open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open EntropyRigidity


open MeasureTheory DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₁ M
variable {s ε a : ℝ} {B : C^∞⟮𝓘(ℝ,E),M;ℝ⟯} {P : ℝ → ℝ}


variable [CompactSpace M] [SigmaCompactSpace M] [Nonempty M]

theorem count (hk : IsKahler g J) (hs : HolField g J (gradG g f)) (h : Controlled g f)
    {m : ℕ} (hd : Rk = 2*m) {ι : Type*} (S : Finset ι) (c : ι → ℝ) (k : ι → ℕ)
    (hz : ∀ x, gradFun g f x = 0 → ∃ i ∈ S, c i = f x ∧
      ∀ y ∈ criticalLevel g f (f x), Module.finrank ℝ (space g f y 0) ≤ 2*k i) :
    m < ∑ i ∈ S, (k i + 1) := by
  classical
  by_contra! hle
  obtain ⟨L,hl,_,hr⟩ := list_of_levels S c (fun i => k i + 1)
  let T := List.replicate (m-L.length) (0:ℝ)
  have ht : (L ++ T).length = m := by
    simp only [List.length_append,T,List.length_replicate]; omega
  have hm := root_moment hk hs h hd (rootsProduct_smooth (L ++ T)) (by
    intro x hx
    obtain ⟨i,hi,he,hu⟩ := hz x hx
    have hp := Finset.single_le_sum (f := fun j => k j + 1) (fun _ _ => Nat.zero_le _) hi
    refine ⟨k i,by omega,hu,?_⟩
    rw [show rootsProduct (L ++ T) = _ from funext (rootsProduct_append L T),← he]
    exact (hr i hi).mul (rootsProduct_smooth T))
  rw [rootsProduct_top _ _ ht] at hm
  let : (μg g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have he := DifferentialGeometry.Analysis.eq_zero_of_integral_eq_zero_of_continuous_nonneg
    (μg g) (continuous_const (y := (m.factorial:ℝ))) (fun _ => by positivity)
    (int_of_cont g continuous_const) hm
  have hn : (m.factorial:ℝ) ≠ 0 := by positivity
  exact hn (congrFun he (Classical.arbitrary M))

end AncientKRF.Soliton.Hamiltonian
end

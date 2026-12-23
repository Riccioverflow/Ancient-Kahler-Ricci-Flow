import KRFRank.HamHessian

/-! # Orthonormal Hessian eigenbasis and parity of the eigenspace dimensions -/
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



/-- The metric fiber eigenbasis construction follows KRFSplitting.Eigen, adapted
from DifferentialGeometry/Geometry/Curvature/CurvatureRicciContraction.lean
(Apache-2.0, see DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE). -/
theorem eigenbasis (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) :
    ∃ (e : Module.Basis (Fin Rk) ℝ (V x)) (d : Fin Rk → ℝ),
      (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ i, Eigen g f x (e i) (d i) := by
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I₁) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I₁ x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I₁ x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I₁ x) _ _ _
      D.toCore
  let : InnerProductSpace Real (TangentSpace I₁ x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I₁ x) _ _ _ D.toCore.toCore
  let T : TangentSpace I₁ x →ₗ[Real] TangentSpace I₁ x :=
    (hess g f x).toLinearMap
  have hT : T.IsSymmetric := by
    intro X Y
    rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (T X) Y,
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D X (T Y)]
    exact symmetric g f x X Y
  let n := Module.finrank Real E
  have hn : Module.finrank Real (TangentSpace I₁ x) = n := rfl
  let ob := hT.eigenvectorBasis hn
  let basis : Module.Basis (Fin n) Real (TangentSpace I₁ x) := ob.toBasis
  let rho : Fin n → Real := fun i => hT.eigenvalues hn i
  have horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    change D.inner (ob i) (ob j) = if i = j then 1 else 0
    exact hinner.symm.trans (ob.inner_eq_ite i j)
  have heigen (i : Fin n) :
      hess g f x (basis i) = rho i • basis i := by
    change T (ob i) = rho i • ob i
    exact hT.apply_eigenvectorBasis hn i
  exact ⟨basis,rho,horth,heigen⟩

def space (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (a : ℝ) : Submodule ℝ (V x) :=
  Module.End.eigenspace (hess g f x).toLinearMap a

omit [T2Space M] in
theorem mem_space {a : ℝ} : v ∈ space g f x a ↔ Eigen g f x v a :=
  Module.End.mem_eigenspace_iff

omit [T2Space M] in
theorem even_space (hk : IsKahler g J) (hs : HolField g J (gradG g f)) (x : M) (a : ℝ) :
    Even (Module.finrank ℝ (space g f x a)) := by
  let W := space g f x a
  let L : V x →ₗ[ℝ] V x := J x
  have hL : ∀ v ∈ W, L v ∈ W := fun _ hv => mem_space.mpr ((mem_space.mp hv).rotate hs)
  exact even_complex_dim (L.restrict hL) fun v => Subtype.ext (hk.square x v)


theorem eigen_count (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Eigen g f x (e i) (d i)) (a : ℝ) :
    (Finset.univ.filter fun i => d i = a).card = Module.finrank ℝ (space g f x a) := by
  classical
  let S := Finset.univ.filter fun i => d i = a
  let B : S → TangentSpace I₁ x := fun i => e i.val
  have hi : LinearIndependent ℝ B := e.linearIndependent.comp _ Subtype.val_injective
  have hs : Submodule.span ℝ (Set.range B) = space g f x a := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply mem_space.mpr
      rw [← (Finset.mem_filter.mp i.property).2]
      exact hd i.val
    intro v hv
    have hw := mem_space.mp hv
    rw [← orth_coordinates e he v]
    apply Submodule.sum_mem
    intro i _
    by_cases hia : d i = a
    · have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hia⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,him⟩,rfl⟩)
    have hR := symmetric g f x (e i) v
    rw [hd i,hw,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hR
    have hz : g.inner x (e i) v = 0 := by
      apply (mul_eq_zero.mp (show (d i-a) * g.inner x (e i) v = 0 by
        linarith only [hR])).resolve_left (sub_ne_zero.mpr hia)
    rw [hz,zero_smul]
    exact Submodule.zero_mem _
  have hdim := finrank_span_eq_card hi
  rw [hs,Fintype.card_coe] at hdim
  exact hdim.symm

theorem paired (hk : IsKahler g J) (h : HolField g J (gradG g f))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Eigen g f x (e i) (d i)) : Newton.Paired d Finset.univ := by
  intro a
  rw [eigen_count he hd]
  exact even_space hk h x a

end AncientKRF.Soliton.Hamiltonian
end

import KRFRank.SolitonPair
import DifferentialGeometry.Geometry.Bundle.OrthonormalFrame

/-! # A smooth local orthonormal frame with prescribed rotation weights at the center -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

structure AdaptedFrame (g : SmoothRiemannianMetric I₄ M) (p : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (U : Set M) (Z : Fin 4 → ∀ x : M, TangentSpace I₄ x) : Prop where
  opened : IsOpen U
  point : p ∈ U
  smooth : ∀ i, ContMDiffOn I₄ ((I₄).prod 𝓘(ℝ,Eu)) ∞
    (fun y => (⟨y,Z i y⟩ : TangentBundle I₄ M)) U
  atCenter : ∀ i, Z i p = e i
  expansion : ∀ x ∈ U, ∀ v : TangentSpace I₄ x,
    ∑ i, (g.inner x v (Z i x))^2 = g.inner x v v

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem WeightFrame.adapted (hw : WeightFrame g p e a b) :
    ∃ U Z, AdaptedFrame g p e U Z := by
  let : RiemannianBundle (TangentSpace I₄ : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I₄ ∞ Eu (TangentSpace I₄ : M → Type _) :=
    ⟨g.inner,g.contMDiff,fun _ _ _ => rfl⟩
  have ho : Orthonormal ℝ (fun i => e i) := orthonormal_iff_ite.mpr hw.orth
  obtain ⟨U,hU,hp,Z,hs,hz,he⟩ :=
    exists_contMDiff_orthonormal_sections (V := TangentSpace I₄) (I := I₄) (F := Eu)
      (m := ∞) p (fun i => e i) ho
  refine ⟨U,Z,hU,hp,hs,he,?_⟩
  intro x hx v
  have hd : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I₄ x) := by
    change Fintype.card (Fin 4) = Module.finrank ℝ Eu
    simp
  have hb := ((hz x hx).linearIndependent.span_eq_top_of_card_eq_finrank hd).ge
  have h := (OrthonormalBasis.mk (hz x hx) hb).sum_inner_mul_inner v v
  rw [OrthonormalBasis.coe_mk] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  change g.inner x v (Z i x) ^ 2 = g.inner x v (Z i x) * g.inner x (Z i x) v
  rw [g.symm x (Z i x) v,pow_two]

end AncientKRF.Soliton
end

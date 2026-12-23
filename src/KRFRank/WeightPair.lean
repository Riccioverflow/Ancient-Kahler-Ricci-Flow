import KRFRank.WeightKernel
import KRFRank.ReturnTime

/-! # Unordered pairs of weights at a surface point -/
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
variable {r : ℝ}

def WeightPair (g : SmoothRiemannianMetric I₄ M) (p : M) (a b : ℝ) : Prop :=
  ∃ e, WeightFrame g p e a b ∨ WeightFrame g p e b a

theorem WeightFrame.pair (h : WeightFrame g p e a b) : WeightPair g p a b :=
  ⟨e,.inl h⟩

theorem WeightPair.swap (h : WeightPair g p a b) : WeightPair g p b a := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

theorem WeightPair.vectors (h : WeightPair g p a b) :
    ∃ v w : TangentSpace I₄ p, Weight g p v a ∧ g.inner p v v = 1 ∧
      Weight g p w b ∧ g.inner p w w = 1 := by
  obtain ⟨e,he|he⟩ := h
  · exact ⟨e 0,e 2,by simpa using he.eigen 0,by simp [he.orth],
      by simpa using he.eigen 2,by simp [he.orth]⟩
  exact ⟨e 2,e 0,by simpa using he.eigen 2,by simp [he.orth],
    by simpa using he.eigen 0,by simp [he.orth]⟩

theorem WeightPair.value (h : WeightPair g p a b) (hn : hamiltonNormalized g f 1)
    (hp : gradFun g f p = 0) : f p - 2 = -2*(a+b) := by
  obtain ⟨e,he|he⟩ := h
  · exact he.value hn hp
  rw [add_comm a b]
  exact he.value hn hp

theorem WeightPair.product (h : WeightPair g p a b) : hessianProduct g p = 8 * a * b := by
  obtain ⟨e,h|h⟩ := h
  · exact hessianProduct_eq h
  rw [hessianProduct_eq h]
  ring

theorem WeightPair.unique (h : WeightPair g p a b) {c d : ℝ} (h' : WeightPair g p c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨e',h'⟩ := h'
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.unique h')
  · exact Or.inr (h.unique h')
  · exact Or.inr (h.unique h').symm
  exact Or.inl (h.unique h').symm

end AncientKRF.Soliton
end

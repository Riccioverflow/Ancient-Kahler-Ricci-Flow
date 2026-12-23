import FullKRF.ComplexFrame

/-! # Existence and normalization of complex orthonormal bases -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
namespace FormPower
omit [SigmaCompactSpace M] [T2Space M]
variable {x : M} {l : ℕ}


structure Unitary (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (x : M) (e : Slot l → TangentSpace (𝓡 n) x) : Prop where
  onb : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0
  pair : ∀ i, J x (e (i,false)) = e (i,true)

variable {e : Slot l → TangentSpace (𝓡 n) x}

theorem Unitary.paired (he : Unitary G J x e) (k : IsKahler G J) : Paired (form G J x) e := by
  constructor
  · rintro ⟨i,(_ | _)⟩ ⟨j,b⟩ hn
    · rw [form_apply,he.pair,he.onb,ite_eq_right (fun h : (i,true) = (j,b) => hn (show i = j from (Prod.mk.inj h).1))]
    · rw [form_apply,← he.pair,k.square,map_neg,neg_apply,he.onb,
        ite_eq_right (fun h : (i,false) = (j,b) => hn (show i = j from (Prod.mk.inj h).1)), neg_zero]
  · intro i
    rw [form_apply,he.pair,he.onb,ite_eq_left rfl]
  · intro i
    rw [form_swap k,form_apply,he.pair,he.onb,ite_eq_left rfl]

theorem Unitary.li (he : Unitary G J x e) : LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun v => G.inner x v (e j)) hc
  simpa [he.onb] using h

theorem ordered_basis (k : IsKahler G J) (x : M) (hd : 2*l = n) :
    ∃ b : Module.Basis (Slot l) ℝ (TangentSpace (𝓡 n) x), Unitary G J x b := by
  obtain ⟨u,h₁,h₂⟩ := half_frame k x hd.le
  let b : Slot l → TangentSpace (𝓡 n) x := fun p => if p.2 then J x (u p.1) else u p.1
  have hu : Unitary G J x b := by
    refine ⟨?_, fun _ => rfl⟩
    have hv (i j : Fin l) : G.inner x (J x (u i)) (u j) = 0 := by
      rw [G.symm,h₂]
    rintro ⟨i,(_ | _)⟩ ⟨j,(_ | _)⟩ <;> simp [b,k.orthogonal,h₁,h₂,hv]
  have hc : Fintype.card (Slot l) = Module.finrank ℝ (TangentSpace (𝓡 n) x) := by
    change _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    simp [Slot,Nat.mul_comm l 2,hd]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hu.li hc,?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact hu

theorem form_power_frame (k : IsKahler G J) (x : M) (hd : 2*l = n) :
    ∃ b : Module.Basis (Slot l) ℝ (TangentSpace (𝓡 n) x),
      Unitary G J x b ∧ power (form G J x) l b = 1 := by
  obtain ⟨b,hb⟩ := ordered_basis k x hd
  exact ⟨b,hb,(hb.paired k).power_eq_one⟩

end FormPower

end Paper
end AncientKRF
end

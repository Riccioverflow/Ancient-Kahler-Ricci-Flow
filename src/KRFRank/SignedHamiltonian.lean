import KRFRank.HamOverlap

/-! # Reversal of a Hamiltonian and its critical estimates -/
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



open EntropyRigidity

theorem hess_signed (g : SmoothRiemannianMetric I₁ M) (f : SF) (σ : ℝ)
    (x : M) (v : V x) : hess g (signed σ f) x v = σ • hess g f x v := by
  apply inner_ext_at g x
  intro u
  rw [inner_hess,signed_hess,← inner_hess,map_smul,smul_apply,smul_eq_mul]

theorem hol_signed (h : HolField g J (gradG g f)) (σ : ℝ) :
    HolField g J (gradG g (signed σ f)) := by
  intro y u
  change hess g (signed σ f) y (J y u) = J y (hess g (signed σ f) y u)
  rw [hess_signed,hess_signed,map_smul]
  exact congrArg (σ • ·) (h y u)

omit [T2Space M] in
theorem gradSq_signed (g : SmoothRiemannianMetric I₁ M) (f : SF) (σ : ℝ) (x : M) :
    gradSq g (signed σ f) x = σ^2 * gradSq g f x := by
  change g.inner x (gradFun g (signed σ f) x) (gradFun g (signed σ f) x) =
    σ^2 * g.inner x (gradFun g f x) (gradFun g f x)
  simp only [signed_grad,map_smul,smul_apply,smul_eq_mul]
  ring

theorem Controlled.sign (h : Controlled g f) {σ : ℝ} (hσ : |σ| = 1) :
    Controlled g (signed σ f) := by
  have hn : σ ≠ 0 := abs_ne_zero.mp (by rw [hσ]; exact one_ne_zero)
  have he : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  constructor
  · intro x v a hv ha
    have hk : Eigen g f x v (σ*a) := by
      have ht := congrArg (σ • ·) ha
      rw [hess_signed,smul_smul,← sq,he,one_smul,smul_smul] at ht
      exact ht
    simpa only [abs_mul,hσ,one_mul] using h.small x v _ hv hk
  · apply (h.finite.image (fun a => σ * a)).subset
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨f y,⟨y,(signed_critical g f hn y).mp hy,rfl⟩,rfl⟩
  intro x hx
  obtain ⟨C,hC,hc⟩ := h.control x ((signed_critical g f hn x).mp hx)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with y hy
  change |σ * f y - σ * f x| ≤ _
  rw [← mul_sub,abs_mul,hσ,one_mul,gradSq_signed,he,one_mul]
  exact hy


end AncientKRF.Soliton.Hamiltonian
end

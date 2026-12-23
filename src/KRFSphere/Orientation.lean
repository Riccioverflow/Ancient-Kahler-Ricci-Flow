import KRFSphere.PlaneSign
import KRFSphere.ComplexAt
import KRFCover.Rotate
import DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.OpenImmersion

/-! # Orientation near a point with complex tangent plane -/
noncomputable section
open Bundle Manifold Set ContinuousAlternatingMap Function Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative exteriorDerivative_apply
  exteriorDerivative_localRepresentation localRep_contDiffOn)
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {u : ℂ → M} {p : ℂ} {r : M → ℝ}

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open Parallel Dolbeault
variable [FiniteDimensional ℝ E] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

def vel (u : ℂ → M) (p : ℂ) : ℂ →ₗ[ℝ] TangentSpace I₁ (u p) :=
  (mfderiv I₀ I₁ u p).toLinearMap


theorem orientation (hk : IsKahler g J) (hu : ∀ z, ComplexAt (D := ℂ) J u z)
    {w : ℂ} (hw : vel u p w = J (u p) (vel u p 1)) :
    ∀ᶠ z in 𝓝 p, ∀ R : TangentSpace I₁ (u z) →ₗ[ℝ] ℝ,
      0 ≤ test (vel u z) (J (u z)) w R := by
  let x := u p
  let f := extChartAt I₁ x ∘ u
  have hc := (hu p).regular
  have hf : ContDiffAt ℝ 1 f p :=
    ((contMDiffAt_extChartAt (I := I₁) (x := u p)).comp p hc).contDiffAt
  have hx : x ∈ chartLeviCivitaGoodSet (I := I₁) x := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact mem_extChartAt_source _
  have hn : ∀ᶠ z in 𝓝 p, u z ∈ chartLeviCivitaGoodSet (I := I₁) x := by
    have ho : IsOpen (chartLeviCivitaGoodSet (I := I₁) x) := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
      exact isOpen_extChartAt_source _
    exact hc.continuousAt.eventually (ho.mem_nhds hx)
  let L := (g.inner x (vel u p 1)).comp (trivFromE I₁ x x)
  let K (z : ℂ) := (L.comp (trivToE I₁ x (u z))).toLinearMap
  have hd (a : ℂ) : ContinuousAt (fun z => trivToE I₁ x (u z) (vel u z a)) p := by
    refine ((hf.continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := a))).congr ?_
    filter_upwards [hn] with z hz
    exact (trivToE_mfderiv_eq_fderiv ((hu z).regular.mdifferentiableAt (by decide))
      (chartLeviCivitaGoodSet_mem_chartAt_source hz) a).symm
  have h₁ (a : ℂ) : ContinuousAt (fun z => K z (vel u z a)) p :=
    L.continuous.continuousAt.comp (hd a)
  have h₂ (a : ℂ) : ContinuousAt (fun z => K z (J (u z) (vel u z a))) p := by
    have hA : ContinuousAt (matrix J x) (f p) :=
      ((Cover.parallel_at hk x).matrix_smooth hx).continuousAt
    apply L.continuous.continuousAt.comp (f := fun z => trivToE I₁ x (u z) (J (u z) (vel u z a)))
    refine ((hA.comp hf.continuousAt).clm_apply (hd a)).congr ?_
    filter_upwards [hn] with z hz
    exact matrix_vector J hz _
  have ht : ContinuousAt (fun z => test (vel u z) (J (u z)) w (K z)) p :=
    ((h₁ 1).mul (h₂ w).neg).sub ((h₁ w).mul (h₂ 1).neg)
  have hne : vel (E := E) u p 1 ≠ 0 := by
    have hinj : Injective (vel (E := E) u p) := (hu p).injective
    exact fun h => one_ne_zero (hinj (h.trans (_root_.map_zero _).symm))
  have hl : 0 < K p (vel u p 1) := by
    change 0 < g.inner x (vel u p 1) (trivFromE I₁ x x (trivToE I₁ x x (vel u p 1)))
    rw [from_to hx]
    exact g.pos _ _ hne
  have hp : 0 < test (vel u p) (J (u p)) w (K p) := by
    rw [test_sq (hk.square _) hw]
    positivity
  filter_upwards [ht.eventually (Ioi_mem_nhds hp)] with z hz
  obtain ⟨t,he⟩ := (hu z).invariant (1:ℂ)
  exact test_nonneg (D := vel u z) (t := t) (w := w) (L := K z) (hk.square _) he hz

end AncientKRF.Sphere.Calculus
end

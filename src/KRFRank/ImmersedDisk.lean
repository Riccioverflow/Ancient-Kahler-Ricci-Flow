import KRFSphere.SphereNull
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # A maximum on a compact set covered by complex immersed disks -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {u : ℂ → M} {p : ℂ} {r : M → ℝ}

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open Parallel Dolbeault
variable [FiniteDimensional ℝ E] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

open DifferentialGeometry.Geometry.Operator

omit [T2Space M] [IsManifold I₁ ∞ M] in
theorem separated (hu : ComplexAt (D := ℂ) J u p) :
    ∀ᶠ z in 𝓝 p, z ≠ p → u z ≠ u p := by
  let A := tangentSpaceCastModel I₁ (u p)
  let B := (tangentSpaceCastModel I₀ p).symm
  let L : ℂ →L[ℝ] E := (A : TangentSpace I₁ (u p) →L[ℝ] E) ∘L mfderiv I₀ I₁ u p ∘L B
  have hL : Injective L := A.injective.comp (hu.injective.comp B.injective)
  have hc : IsClosed (Set.range L) := L.toLinearMap.range.isClosed_of_finiteDimensional
  have hd : HasFDerivAt ((extChartAt I₁ (u p)) ∘ u) L p := by
    have h := (hu.regular.mdifferentiableAt (by decide)).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe,range_id,hasFDerivWithinAt_univ] at h
    exact h
  have ha := L.antilipschitz_of_injective_of_isClosed_range hL hc
  change ∀ᶠ z in 𝓝 p, z ∈ ({p} : Set ℂ)ᶜ → u z ≠ u p
  rw [← eventually_nhdsWithin_iff]
  filter_upwards [hd.eventually_ne (c := (extChartAt I₁ (u p)) (u p)) ha]
    with z hz using fun h => hz (congrArg (extChartAt I₁ (u p)) h)

variable [SigmaCompactSpace M]

/-- Each point lies on an immersed complex disk in the set. A single
disk can pass through a point more than once. -/
def DiskCovered (J : TangentJ I₁ M) (K : Set M) : Prop :=
  ∀ x ∈ K, ∃ (a : ℂ → M) (z : ℂ), a z = x ∧ range a ⊆ K ∧
    ∀ w, ComplexAt (D := ℂ) J a w

theorem DiskCovered.contact (hk : IsKahler g J) {K : Set M} (hK : DiskCovered J K) {b : M → ℝ}
    {x : M} (hx : x ∈ K) (h : IsMaxOn b (K) x) :
    ∃ v : TangentSpace I₁ x, v ≠ 0 ∧
      ∀ (r : M → ℝ) (S : Set M), IsOpen S → x ∈ S → ContMDiffOn I₁ Iᵣ ∞ r S →
        (∀ y, r y ≤ b y) → r x = b x →
          levi g J r x v v ≤ 0 ∧ g.inner x (gradientFun g r x) v = 0 ∧
          g.inner x (gradientFun g r x) (J x v) = 0 := by
  obtain ⟨a,p,hp,ha,hu⟩ := hK _ hx
  have hi := separated (hu p)
  rw [← hp]
  refine ⟨vel a p 1,?_,?_⟩
  · have hinj : Injective (vel (E := E) a p) := (hu p).injective
    exact fun he => one_ne_zero (hinj (he.trans (_root_.map_zero _).symm))
  intro r S ho hs hr hl he
  have hm : IsLocalMax (r ∘ a) p := by
    filter_upwards with z
    change r (a z) ≤ r (a p)
    rw [he,hp]
    exact (hl _).trans (h (ha (mem_range_self _)))
  have hd := (hr.contMDiffAt (ho.mem_nhds hs)).mdifferentiableAt (by decide)
  refine ⟨max_levi_on hk hu hi ho hs hr hm,first_contact g (hu p) hd hm 1,?_⟩
  obtain ⟨w,hw⟩ := (hu p).invariant (1:ℂ)
  rw [← show vel a p w = J (a p) (vel a p 1) from hw]
  exact first_contact g (hu p) hd hm w

end AncientKRF.Sphere.Calculus
end

import KRFRank.ContinuousContact
import KRFOrbit.Action
import KRFCover.Rotate
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.AlongCurveKato
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

/-! # Uniform strain bound for a smooth vector field on a compact manifold -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Analysis.ODE

namespace AncientKRF.Sphere.Dolbeault
open TwoPlanes
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
  {X : SmoothField I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "TM" => TangentBundle I M

omit [I.Boundaryless] [T2Space M] in
theorem strain_continuous (g : SmoothRiemannianMetric I M) (X : SmoothField I M) :
    Continuous (fun p : TM =>
      g.inner p.proj (leviCivitaConnection g X p.proj p.2) p.2) := by
  let B (x : M) := leviCivitaConnection g X x
  have hd : Continuous (fun x : M => (⟨x,B x⟩ : TotalSpace (E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (leviCivitaConnection_homSection_contMDiffAt
      (trivializationAt E (TangentSpace I) x) (Module.finBasis ℝ E) g
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
      (Eventually.of_forall (X.contMDiff.mdifferentiable (by decide))) (X.contMDiff x)).continuousAt
  have hb := FiberBundle.continuous_proj E (TangentSpace I : M → Type _)
  have hv : Continuous (fun p : TM => (⟨p.proj,p.2⟩ : TM)) := continuous_id
  have hw : Continuous (fun p : TM => (⟨p.proj,B p.proj p.2⟩ : TM)) :=
    (hd.comp hb).clm_bundle_apply hv
  have hh := Continuous.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (b := fun p : TM => p.proj) (g.contMDiff.continuous.comp hb) hw hv
  exact (continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp hh)).congr
    fun _ => rfl

omit [I.Boundaryless] in
theorem strain_bound [CompactSpace M] (g : SmoothRiemannianMetric I M) (X : SmoothField I M) :
    ∃ C : ℝ, ∀ (x : M) (v : TangentSpace I x),
      |2 * g.inner x (leviCivitaConnection g X x v) v| ≤ C * g.inner x v v := by
  obtain ⟨K,hK⟩ := (compact_unitVectors g).bddAbove_image
    (f := fun p : TM => |g.inner p.proj (leviCivitaConnection g X p.proj p.2) p.2|)
    (strain_continuous g X).abs.continuousOn
  refine ⟨2*K,fun x v => ?_⟩
  by_cases hz : v = 0
  · simp [hz]
  obtain ⟨a,ha,he⟩ := unit_scale hz g
  have hh : |g.inner x (leviCivitaConnection g X x (a • v)) (a • v)| ≤ K :=
    hK (mem_image_of_mem _ (show (⟨x,a • v⟩ : TM) ∈ unitVectors g from he))
  simp only [map_smul,smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha] at hh he
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_of_mul_le_mul_left _ (mul_pos ha ha)
  calc
    _ = 2 * (a * (a * |g.inner x (leviCivitaConnection g X x v) v|)) := by ring
    _ ≤ 2 * K := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = 2 * K * (a * (a * g.inner x v v)) := by rw [he,mul_one]
    _ = _ := by ring


end AncientKRF.Sphere.Dolbeault
end

import KRFRank.TwoLevels

/-! # Testing Green's identity with inverse powers of the distance to an endpoint -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.Soliton
open EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)



variable {σ a ε : ℝ}

def endPole (σ a ε : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  (σ * (f x - a) + ε)⁻¹

omit [I.Boundaryless] [T2Space M] [CompleteSpace E] [BoundarylessManifold I M]
  [CompactSpace M] in
theorem along_endPole (g : SmoothRiemannianMetric I M)
    (h : ∀ x, σ * (f x - a) + ε ≠ 0) (x : M) (j : ℕ) :
    Along g f x (fun z => (endPole σ a ε f z)^j)
      (-(j : ℝ) * σ * gradSq g f x * (endPole σ a ε f x)^(j+1)) := by
  induction j with
  | zero =>
    simpa only [pow_zero,Nat.cast_zero,neg_zero,zero_mul] using Along.const g f x 1
  | succ j ih =>
    have hf := Along.start g f x f.contMDiff
    have hq := (((Along.const g f x σ).mul (hf.sub (Along.const g f x a))).add
      (Along.const g f x ε)).inv h
    have hj := ih.mul hq
    rw [show (fun z => endPole σ a ε f z ^ (j+1)) =
        (fun z => endPole σ a ε f z ^ j * (σ * (f z - a) + ε)⁻¹) from funext fun z =>
          pow_succ _ _]
    refine ⟨hj.smooth,hj.pair.trans ?_⟩
    dsimp only [endPole,gradSq,pairing]
    push_cast
    ring

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem endPole_zero (g : SmoothRiemannianMetric I M)
    (hσ : σ ^ 2 = 1) (h : ∀ x, σ * (f x - a) + ε ≠ 0) (j : ℕ) :
    let q := endPole σ a ε f
    let Y := fun x => q x ^ j * (σ * ΔG g f x - j * q x * gradSq g f x)
    Integrable Y (μg g) ∧ (∫ x, Y x ∂μg g) = 0 := by
  let q := endPole σ a ε f
  let w (z : M) := σ * q z ^ j
  have ha (x : M) := (Along.const g f x σ).mul (along_endPole g h x j)
  have hw : Smooth w := fun x => (ha x).smooth x
  have he : (fun x => q x ^ j * (σ * ΔG g f x - j * q x * gradSq g f x)) =
      (fun x => w x * ΔG g f x + pairing g w f x) := by
    funext x
    have hp : pairing g w f x =
        σ * (-(j : ℝ) * σ * gradSq g f x * q x ^ (j+1)) + q x ^ j * 0 := (ha x).pair
    rw [hp,pow_succ]
    unfold w
    linear_combination (j * gradSq g f x * q x ^ j * q x) * hσ
  dsimp only
  rw [he]
  exact green_block g f hw

end AncientKRF.Soliton
end

import KRFRank.PastTests
import KRFRank.PastExhaustion

/-! # Preservation for a finite origin strictly before the final time -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Past
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)
variable [SigmaCompactSpace M]

open Jets Harnack.Local
variable {a b t K : ℝ} {ρ : ℝ → M → ℝ}

structure ContinuousTests (h : DataOnPast S J) (ρ : ℝ → M → ℝ) (a b : ℝ) : Prop where
  charts : ∀ ε L R : ℝ, ∀ p : ℝ × M, p.1 ∈ Ioc a b →
    ∃ e : ∀ x, E →ₗ[ℝ] TangentSpace I x, (∀ᶠ q in 𝓝 p, Function.Bijective (e q.2)) ∧
      ∀ y ∈ params E R,
        ContinuousAt (fun z : (ℝ × M) × (E × E × ℝ) =>
          localTest ((system h a).test ρ ε L a) (system h a).g e z.1 z.2) (p,y)
  past : ∀ ε L : ℝ, ∀ t ∈ Ioc a b, ∀ x w z, ContinuousWithinAt
    (fun s => (system h a).test ρ ε L a s x w z) (Iio t) t

theorem preservation [NeZero (Module.finrank ℝ E)]
    (h : DataOnPast S J) (hb0 : b < 0)
    (hr : Exhaustion S ρ K a b) (hcont : ContinuousTests h ρ a b)
    (t : ℝ) (ht : t ∈ Ioc a b) (x : M) (w v : TangentSpace I x) :
    0 ≤ (blocks S (clock a t) (h.kahler t) x).pair (J x) w v := by
  obtain ⟨c,hc,hc',hb⟩ := system_bounds h (a := a) (b := b) (ht.1.le.trans (ht.2.trans hb0.le))
  let L := K + 27 * (Module.finrank ℝ E : ℝ) * c + 2*c + 1
  have hk := hr.hk
  have hl : 0 ≤ L := by unfold L; positivity
  have hl' : 27 * (Module.finrank ℝ E : ℝ) * c + 2*c < L-K := by unfold L; linarith
  apply (system h a).remove_weight ρ L a t x w v
  intro ε he
  have s : TestSystem.Slab E (system h a) ρ ε L a b c :=
    ⟨hc',he,hl,hr.lower,hr.compact,hb,hcont.charts ε L _,hcont.past ε L⟩
  refine s.nonneg ?_ t ht x w v
  intro r hrt y u z
  obtain ⟨φ,hφ⟩ := hr.support r hrt y
  exact excludes h (hrt.2.trans_lt hb0) s hc hk hl' hrt y u z hφ

theorem continuous_tests (h : DataOnPast S J) (hr : Exhaustion S ρ K a t) (ht : t < 0) :
    ContinuousTests h ρ a t := by
  refine ⟨?_,past h hr ht⟩
  intro ε L R p hp
  obtain ⟨V,hV⟩ := basis_near (S.metric p.1) p.2
  refine ⟨basisMap V,continuous_snd.continuousAt.eventually hV,?_⟩
  intro y hy
  let X := (ℝ × M) × (E × E × ℝ)
  let s : X → ℝ := fun q => q.1.1
  let x : X → M := fun q => q.1.2
  have hs : Continuous s := continuous_fst.comp continuous_fst
  have hx : Continuous x := continuous_snd.comp continuous_fst
  have hi : Function.Injective (basisMap V (x (p,y))) := hV.self_of_nhds.1
  have hw := unit_slot h hs hx (z := (p,y)) (hp.2.trans_lt ht) V (u := fun q => q.2.1)
    (continuous_fst.comp continuous_snd).continuousAt hi hy.1 a
  have hv := unit_slot h hs hx (z := (p,y)) (hp.2.trans_lt ht) V (u := fun q => q.2.2.1)
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt hi hy.2.1 a
  have hc : ContinuousAt (fun q : X => q.2.2.2) (p,y) := by fun_prop

  exact perturbed_at h hs hx (z := (p,y)) (hp.2.trans_lt ht) hp.1 hw (hv.smul hc) (hr.cont p hp) ε L

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [T2Space (TangentBundle I M)]

theorem finite (h : DataOnPast S J) (ha : a < t) (ht : t < 0)
    (x : M) (w v : TangentSpace I x) :
    0 ≤ (blocks S (clock a t) (h.kahler t) x).pair (J x) w v := by
  obtain ⟨ρ,K,hρ⟩ := exhaustion h x (a := a) (b := t) ht
  exact preservation h ht hρ (continuous_tests h hρ ht) t ⟨ha,le_rfl⟩ x w v

end Harnack.Past
end AncientKRF
end

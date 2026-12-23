import FullKRF.ModelOrbit
import FullKRF.FiniteRealFactors

/-! # Lemma 2.6 for all real dimensions and all noncollapsing constants -/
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

open Conjugacy

/-- A metric in Definition 2.5, allowing the underlying smooth manifold to vary. -/
structure RealModel (n : ℕ) (κ : ℝ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [manifold : IsManifold (𝓡 n) ∞ X]
  [separated : T2Space X]
  [sigma : SigmaCompactSpace X]
  [connected : ConnectedSpace X]
  g : SmoothRiemannianMetric (𝓡 n) X
  member : InRealModuli g κ

attribute [instance] RealModel.top RealModel.charts RealModel.manifold
  RealModel.separated RealModel.sigma RealModel.connected

namespace RealModel

abbrev Label := Σ A : RealFactor.Packed.{u}, Σ m : ℕ, Set (A.2.rotations m)

def Presents (Z : RealModel.{u} n κ) (D : Label.{u}) : Prop :=
  ∃ p : D.1.2.total D.2.1 → Z.X, ModelProjection D.2.2 Z.g p

theorem labels (n : ℕ) (κ : ℝ) :
    ∃ s : Set Label.{u}, s.Finite ∧ ∀ Z : RealModel.{u} n κ, ∃ D ∈ s, Z.Presents D := by
  obtain ⟨I,hI,A,hA⟩ := RealFactor.finite_up_to.{u} n
  let N := ⌈groupBound n κ⌉₊
  have hact (i : I) (m : Fin (n+1)) :
      ∃ s : Set (Set ((A i).2.rotations m.val)), s.Finite ∧
        ∀ (Γ : Type u) [Group Γ] [Finite Γ], Nat.card Γ ≤ N →
          ∀ ρ : Γ →* (A i).2.rotations m.val, ∃ S ∈ s, Related (range ρ) S :=
    ((A i).2.rotations_finite_actions m.val).bounded N
  choose s hs hs' using hact
  let D (i : I) (m : Fin (n+1)) (S : Set ((A i).2.rotations m.val)) : Label.{u} :=
    ⟨A i,m.val,S⟩
  refine ⟨⋃ i, ⋃ m, D i m '' s i m,
    finite_iUnion fun i => finite_iUnion fun m => (hs i m).image _,?_⟩
  intro Z
  obtain ⟨P⟩ := Z.member.quotient
  have hd := P.dim
  obtain ⟨i,hi⟩ := hA P.N (by omega)
  obtain ⟨ρ,hρ⟩ := P.action_class hi
  let m : Fin (n+1) := ⟨P.m,by omega⟩
  let : Finite P.Γ := P.finite
  have hN : Nat.card P.Γ ≤ N := by
    have hh : (Nat.card P.Γ : ℝ) ≤ (N : ℝ) := (eq_2_2 Z.member P).trans (Nat.le_ceil _)
    exact_mod_cast hh
  obtain ⟨S,hS,hr⟩ := hs' i m P.Γ hN ρ
  exact ⟨D i m S,mem_iUnion₂.mpr ⟨i,m,mem_image_of_mem _ hS⟩,hρ S hr⟩

end RealModel

/-- Lemma 2.6. A finite list of members of the moduli space meets every isometry class. -/
theorem lemma_2_6 (n : ℕ) (κ : ℝ) :
    ∃ s : Finset (RealModel.{u} n κ), ∀ Z : RealModel.{u} n κ, ∃ W ∈ s,
      ∃ e : Z.X ≃ W.X, ∀ x y, riemannianEDistOf W.g (e x) (e y) =
        riemannianEDistOf Z.g x y := by
  classical
  obtain ⟨s,hs,hp⟩ := RealModel.labels.{u} n κ
  let t := {D | D ∈ s ∧ ∃ Z : RealModel.{u} n κ, Z.Presents D}
  have ht : t.Finite := hs.subset fun _ h => h.1
  let : Finite t := ht
  have he (i : t) : ∃ Z : RealModel.{u} n κ, Z.Presents i.val := i.property.2
  choose f hf using he
  refine ⟨(finite_range f).toFinset,fun Z => ?_⟩
  obtain ⟨D,hD,g⟩ := hp Z
  let i : t := ⟨D,hD,Z,g⟩
  obtain ⟨p,hp⟩ := g
  obtain ⟨q,hq⟩ := hf i
  exact ⟨f i,(finite_range f).mem_toFinset.mpr (mem_range_self i),hp.isometric hq⟩

end Paper
end AncientKRF
end

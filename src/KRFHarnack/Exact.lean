import KRFHarnack.Coordinates
import KRFHarnack.Hessian
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.BlockInterface.Defs

/-! # The paired null-vector inequality for the pinned exact block reaction. -/
noncomputable section
namespace AncientKRF.Harnack.Data
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.RicciFlow

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι] (D : Data V)
  {e : ι → V} {x y : V} {X X' Y : ι → ℝ}

def exactBlock (e : ι → V) (X Y : ι → ℝ) : ℝ :=
  hamiltonBlockExactEvolution
    (fun i j k l => D.K (e i) (e j) (e k) (e l))
    (fun i j k => D.P (e i) (e j) (e k))
    (fun i j => D.M (e i) (e j)) (wedge X Y) X

theorem le_exactBlock (e : ι → V) (X Y : ι → ℝ) :
    D.hJ e X Y ≤ D.exactBlock e X Y := by
  unfold hJ exactBlock hamiltonBlockExactEvolution
  rw [hamiltonBlock_pre_square_eq_j_add_sigma_square]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem paired_exact {J : V →ₗ[ℝ] V} (hj : SkewFrame e J) (h : Compatible D J)
    (hx : Represents e X x) (hx' : Represents e X' (J x)) (hy : Represents e Y y)
    (pos : ∀ u v, 0 ≤ D.pair J u v) (z : D.pair J x y = 0) :
    0 ≤ D.exactBlock e X Y + D.exactBlock e X' Y := by
  refine le_trans ?_ (add_le_add (D.le_exactBlock e X Y) (D.le_exactBlock e X' Y))
  rw [D.hJ_eq hx hy,D.hJ_eq hx' hy]
  exact D.null_reaction hj h x y pos z

end AncientKRF.Harnack.Data

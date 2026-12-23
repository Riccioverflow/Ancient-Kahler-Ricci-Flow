import KRFHarnack.Exact
noncomputable section
namespace AncientKRF.Harnack.Data
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.RicciFlow
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (D : Data V)
  {ι : Type*} [Fintype ι] {e : ι → V} {x y : V} {X Y : ι → ℝ}

theorem sigma_eval (hx : Represents e X x) (hy : Represents e Y y) (i j : ι) :
    hamiltonBlockSigma (fun a b c d => D.K (e a) (e b) (e c) (e d))
      (fun a b c => D.P (e a) (e b) (e c)) (wedge X Y) X i j =
    D.shiftP y (e i) (e j) x := by
  have h : SeparatelyLinear (fun u v => D.K (e i) (e j) u v) := by
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;> simp
  unfold hamiltonBlockSigma
  rw [hx.apply (D.P (e i) (e j)) (map_add _) (fun r u => map_smul _ r u),
    wedge_sum hx hy _ h, D.last_skew _ _ y x,shiftP_apply]
  ring

theorem exact_eval (hx : Represents e X x) (hy : Represents e Y y) :
    D.exactBlock e X Y = reaction e (D.shiftM y) (D.B x) (D.shiftP y x) +
      ∑ i, ∑ j, D.shiftP y (e i) (e j) x ^ 2 := by
  rw [← D.hJ_eq hx hy]
  unfold hJ exactBlock hamiltonBlockExactEvolution
  rw [hamiltonBlock_pre_square_eq_j_add_sigma_square]
  simp only [hamiltonBlockSigmaSquare, D.sigma_eval hx hy]

theorem cancel_mixed (e : ι → V) :
    2 * (∑ i, contract e (D.P (e i)) (D.P (e i)).flip) =
    ∑ i, ∑ j, ∑ k, (D.P (e i) (e j) (e k)) ^ 2 := by
  simp only [contract, LinearMap.flip_apply, Finset.mul_sum]
  apply symmetric_sum
  intro i j
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have h := D.cycP (e i) (e j) (e k)
  rw [D.skewP (e k) (e i)] at h
  rw [D.skewP (e j) (e i)]
  linear_combination -2 * D.P (e i) (e j) (e k) * h


end AncientKRF.Harnack.Data

module

public import CoreLean.WilsonLoop.Core.CellIdentity
public import CoreLean.WilsonLoop.Core.CellIdentityTail
public import CoreLean.WilsonLoop.Core.SmallDomainAgreement
public import CoreLean.WilsonLoop.Core.TorusAgreement
public import CoreLean.WilsonLoop.Proof.CellEnergy

/-!
# Infinite-volume cell cancellation and the difference of action coefficients

Supplement `lem:cell-identity`(iii) and `lem:affine-two-runs`. Index domains by
finite sets of integer cube indices. Their images on the successive covers
eventually give the infinite-volume Hessian, summed over one cell. For the
comparison the input is the Cauchy estimate on the affine variations.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- One domain's contribution on a cover (Supplement `lem:cell-identity`).
The integer indices are reduced modulo the number of cubes. Only domains
through the chosen cell contribute. -/
def RegularFamily.affineCellTerm {n : ℕ} [NeZero n] {π c : CubeGrid n}
    (E : RegularFamily N π c) (hG : G.LieInput) (a : ℝ) (b o : Fin 4 → ℤ)
    (F F' : Fin 4 → Fin 4 → Mat) (X : Finset (Fin 4 → ℤ)) : ℂ :=
  let Y : Finset π.Idx := X.image fun x μ ↦ x μ
  if Y ∈ Cubes.domains π.num ∧ (fun μ ↦ ↑(b μ)) ∈ Y then
    ∑ z ∈ c.pointsIn (π.sites fun μ ↦ b μ), E.mixedAffineForm hG a (fun μ ↦ o μ) F F' Y z
  else 0

/-- Supplement `lem:cell-identity`(ii) in physical units. -/
theorem affineActionHessian_eq {C : CubeSystem} {j : ℕ} (hj : j ≤ C.k)
    (h32 : 32 * (C.pi j hj).side ≤ C.size) (b : (C.pi j hj).Idx)
    (o : Site C.size) (ho : o ∈ (C.pi j hj).sites b) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F ν μ = -F μ ν) (hF' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
      fderiv ℂ (fderiv ℂ (fun A : Form1 N C.size ↦
        weightedAction ((C.cells j hj).hat z) (expMul (C.spacing 0) A 1))) 0
        (constCurvatureForm (C.spacing 0) o F) (constCurvatureForm (C.spacing 0) o F') =
      (C.M : ℂ) ^ 4 * (C.spacing j : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0 := by
  rw [sum_hessian_weightedAction_constCurvatureForm
    (Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj)) b _
    (C.spacing_pos 0) o ho h32 F F' hF hF', CubeSystem.card_pointsIn_pi hj,
    Scales.cells_side, Scales.spacing_eq_pow_mul j]
  push_cast
  ring

section

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem}

local notation "T" m => C.onTorus (C.mT + m) (Nat.le_add_right _ _)

/-- Supplement `lem:cell-identity`(iii), with the action evaluated by (ii).
The coefficient of [WL] `eq:beta-definition` has reference length half the
period. The families on the covers and Core `eq:small-domain-agreement`
are inputs pending [WL] `lem:infinite-volume` and issues #95 and #96. -/
theorem cellIdentity_infiniteVolume (hsimple : G.IsSimple) (hL : 49 ≤ C.L)
    {j : ℕ} (hj : j + 1 ≤ C.k)
    (Φ : ∀ m : ℕ, StepFrame (T m) G)
    (E : ∀ m : ℕ, ∀ i : ℕ, ∀ hi : i ≤ C.k, RegularFamily N ((T m).pi i hi) ((T m).cells i hi))
    {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} (hP₀ : P₀.Good)
    {βd Br : ℝ} {mc : ℕ} (hd : βd ≤ P₀.βb) (hP : ∀ m, (Φ m).Pd.HasNumbers P₀ βd Br mc)
    (hmin : ∀ m, (Φ m).c.minimiser.IsMinimalOrbit (Φ m).c.hr (Φ m).c.hG)
    {α₀ α₁ E₀ κ β : ℝ} (ha : 0 < α₀) (ha' : 0 < α₁) (hκ : polarisationKappa ≤ κ)
    (hn : ∀ m, (Φ m).c.ᾱ₀ = α₀ ∧ (Φ m).c.ᾱ₁ = α₁ ∧ (Φ m).c.κ = κ ∧
      (Φ m).ref = (Φ 0).ref) (hδ : (C.M : ℝ)⁻¹ ≤ (Φ 0).ref.δ₆)
    (hr : ∀ m, (E m (j + 1) hj).IsRegular G (fun X ↦ pairSpace (Φ m).Pd (j + 1)
      (((T m).pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hcov : ∀ m, (Φ m).c.IsCovariantFamily hj (E m (j + 1) hj))
    (hag : ∀ m, Cover.AgreeOnSmallDomains (S := (Φ m).D₀.toSeqDom)
      (S' := (Φ (m + 1)).D₀.toSeqDom) (d := 1) ⟨rfl, rfl, rfl, rfl⟩
      (Φ m).Q₀ (Φ (m + 1)).Q₀ (j + 1) α₀ α₁
      (regularTermFamily (Φ m).D₀ (E m) (j + 1))
      (regularTermFamily (Φ (m + 1)).D₀ (E (m + 1)) (j + 1)))
    (href : ∀ m, (Φ m).ℓr = ellT C.L (C.mT + m) / 2)
    (hc : ∀ m, (Φ m).IsCoefficient (E m) E₀ β (j + 1) hj)
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((T m).pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (E m (j + 1) hj).affineCellTerm (Φ m).c.hG
        (C.spacing 0) b o F F' X = H X) ∧
      HasSum H ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) := by
  have _ := @RegularFamily.exists_sum_norm_mixedAffineForm_le
  have _ := @RegularFamily.mixedAffineForm_self
  have _ := @exists_norm_cellEnergy_le
  have _ := @affineActionHessian_eq
  sorry

open GaugeGroup GaugeGroup.LieSpace in
omit [ConnectedSpace G.carrier] in
/-- The single curvature component of unit trace norm in Supplement `lem:affine-two-runs`.
It gives the action `M⁴ aⱼ⁴` in `affineActionHessian_eq`. -/
theorem exists_unit_curvature (hsimple : G.IsSimple) :
    ∃ F : Fin 4 → Fin 4 → Mat, (∀ μ ν, F μ ν ∈ G.lieC) ∧ (∀ μ ν, F ν μ = -F μ ν) ∧
      (∀ μ ν, μ < ν → (μ, ν) ≠ (0, 1) → F μ ν = 0) ∧
      (∑ μ, ∑ ν, if μ < ν then ntr (F μ ν * F μ ν) else 0) = 1 := by
  have hG := G.lieInput_of_compactSpace
  have := hsimple.nontrivial_lieSpace hG
  obtain ⟨u, hu⟩ := exists_norm_eq (LieSpace hG) zero_le_one
  have ht : ntr (val u * val u) = 1 := by
    rw [ntr, trace_val_mul_val, real_inner_self_eq_norm_sq, hu]
    simp [NeZero.ne N]
  let V (μ ν : Fin 4) := if (μ, ν) = (0, 1) then val u else 0
  have hv (μ ν) : V μ ν ∈ G.lieC := by
    unfold V
    split
    · exact G.lie_subset_lieC (LieSpace.val_mem u)
    · exact (G.lieCSubmodule hG).zero_mem
  refine ⟨fun μ ν ↦ V μ ν - V ν μ, fun μ ν ↦
    (G.lieCSubmodule hG).sub_mem (hv μ ν) (hv ν μ), fun μ ν ↦ (neg_sub ..).symm, ?_, ?_⟩
  · intro μ ν h hne
    have hn : (ν, μ) ≠ (0, 1) := by
      intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact (by norm_num : ¬(1 : Fin 4) < 0) h
    simp only [V, ite_eq_right hn, ite_eq_right hne, sub_self]
  · norm_num [Fin.sum_univ_succ, V, ht, show ntr (0 : Mat) = 0 by simp [ntr]]

end

variable {ι : Type} {A B : ι → ℂ} {βA βB : ℝ}

/-- Subtract the two cancellation identities of Supplement `lem:affine-two-runs`. -/
theorem abs_beta_sub_mul_le {T : ℂ} {D : ℝ} (hA : HasSum A (βA * T))
    (hB : HasSum B (βB * T)) (h : ‖∑' X, (B X - A X)‖ ≤ D) :
    |βB - βA| * ‖T‖ ≤ D := by
  rw [(hB.sub hA).tsum_eq, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

/-- The Cauchy estimate of Supplement `lem:affine-two-runs` for a unit
curvature component, summed over the `M⁴` base points of one domain. -/
def AffineVariationBound (A B : ι → ℂ) (d : ι → ℝ) (κ C F M a : ℝ) : Prop :=
  ∀ X, ‖B X - A X‖ ≤ C * F * Real.exp (-κ * d X) * M ^ 6 * (2 + d X) ^ 2 * a ^ 4

/-- Supplement `eq:affine-two-runs`. With a single component of unit trace
norm the common action is `M⁴ aⱼ⁴`. Use Core `eq:domain-sum` on the contributing
domains, absorbing the square in the affine Cauchy bound into the exponential. -/
theorem abs_beta_sub_le {d : ι → ℝ} {κ C F M a : ℝ}
    (hκ : kappaC + 1 ≤ κ) (hd : ∀ X, 0 ≤ d X) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hM : 0 < M) (ha : 0 < a)
    (hA : HasSum A ((βA : ℂ) * ((M : ℂ) ^ 4 * (a : ℂ) ^ 4)))
    (hB : HasSum B ((βB : ℂ) * ((M : ℂ) ^ 4 * (a : ℂ) ^ 4)))
    (hsum : ∀ s : Finset ι, (∀ X ∈ s, B X ≠ A X) →
      ∑ X ∈ s, Real.exp (-kappaC * d X) ≤ PolymerGrid.D7)
    (h : AffineVariationBound A B d κ C F M a) :
    |βB - βA| ≤ 4 * PolymerGrid.D7 * C * M ^ 2 * F := by
  classical
  let K := 4 * C * F * M ^ 6 * a ^ 4
  have hK : 0 ≤ K := by unfold K; positivity
  have ht (X) : ‖B X - A X‖ ≤ K * Real.exp (-kappaC * d X) := by
    have he := Real.two_add_sq_le_four_mul_exp (hd X)
    refine (h X).trans ?_
    calc
      _ ≤ C * F * Real.exp (-κ * d X) * M ^ 6 * (4 * Real.exp (d X)) * a ^ 4 := by gcongr
      _ = K * Real.exp (-κ * d X + d X) := by rw [Real.exp_add]; unfold K; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_right hκ (hd X)])) hK
  have hb : ‖∑' X, (B X - A X)‖ ≤ K * PolymerGrid.D7 := by
    refine le_of_tendsto ((hB.sub hA).summable.hasSum.norm) (Eventually.of_forall fun s ↦ ?_)
    let u := s.filter fun X ↦ B X ≠ A X
    have hu : ∀ X ∈ u, B X ≠ A X := fun _ hx ↦ (mem_filter.mp hx).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum u hu) hK)
    rw [mul_sum, ← sum_filter_of_ne (p := fun X ↦ B X ≠ A X) (fun _ _ ↦ sub_ne_zero.mp)]
    exact norm_sum_le_of_le _ fun X _ ↦ ht X
  have hβ := abs_beta_sub_mul_le hA hB hb
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hM.le] at hβ
  apply le_of_mul_le_mul_right _ (by positivity : 0 < M ^ 4 * a ^ 4)
  exact hβ.trans_eq (by unfold K; ring)

end CoreLean.WilsonLoop

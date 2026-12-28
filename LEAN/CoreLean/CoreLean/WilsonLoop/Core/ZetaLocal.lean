module

public import CoreLean.WilsonLoop.Core.BoundaryChangeTests
public import CoreLean.WilsonLoop.Core.StepFieldLocality
public import CoreLean.WilsonLoop.Core.ZetaComponents

@[expose] public section

/-!
# The deviation tests in the weight of the failed tests after the change of variables

The deviation tests in `ζ(Ω^c_{n+1})` are those of the cubes `□'` of `𝗌_{n+1}` which are not contained in `Ω_{n+1}`.  For a cube next to `Ω_{n+1}` they
read the field `V_n` at bonds with an end in `Ω_{n+1}`, where `V_n = e^{i g_n A} V^{(n)}` depends on the background.  After the change of variables
`A = Ψ_{n+1}(A')` near the boundary these bonds lie in `𝖲` and not in `𝖳`, so that `V_n = e^{i g_n A'} V^{(n)}_𝖸` there: the tests are functions of the
fields of one component (Core, `prop:boundary-change`(iii), which states this for the cubes of `S_{n+1}`).
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

section Geometry

open Blocks

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-- A bond of the test of a cube which is not contained in `Ω` is not a bond of the tests of the fluctuation. -/
theorem CubeSystem.notMem_fluctTestBonds_of_notMem (hM : (C.L + 9) * C.M₂ ≤ C.M) {Ω : Finset (C.r (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
    (hc : Label.sCube hk c ∉ Ω) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) : b ∉ C.fluctTestBonds hk Ω := fun hbT => by
  have h1 : (C.s (n + 1) hk).centre c ∈ cubeSupport C (n + 1) hk c 4 := by
    rw [cubeSupport, unionSites_enlargeIter_refine (C.m_side_dvd_s hk), singleton_biUnion, mem_siteBox, dinf_self]
    exact Nat.zero_le _
  have h2 := CubeSystem.cubeSupport_four_subset_of_mem_fluctTestBonds hM hb hbT h1
  rw [mem_unionSites, cubeOf_centre_eq_parent (C.s_side_dvd_r hk)] at h2
  exact hc h2

/-- **A bond of the test of a cube which is not contained in `Ω_{n+1}` with an end in `Ω_{n+1}` is a bond of `𝖲`.** -/
theorem Label.mem_stepBoundaryBonds_of_notMem {ℓ : Label C n} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (hM : (C.L + 9) * C.M₂ ≤ C.M)
    {c : (C.s (n + 1) hk).Idx} (hc : sCube hk c ∉ (σ.region : Finset _)) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c)
    (hbΩ : b ∈ C.stepBonds hk σ.region) : b ∈ (ℓ.step σ hLR).stepBoundaryBonds n hk := by
  -- an end `x` of the bond in `Ω_{n+1}`, and the cube `d` of `𝗌_{n+1}` which contains it
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _),
      x = (C.cells n hk.le).centre b.2 ∨ x = (C.cells n hk.le).centre (b.2 + unit _ b.1) := by
    rcases C.mem_stepBonds.1 hbΩ with h | h
    exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
  have hxd : x ∈ cubeSupport C (n + 1) hk ((C.s (n + 1) hk).cubeOf x) 2 := by
    rw [cubeSupport, mem_unionSites]
    exact subset_enlargeIter _ _ (mem_refine.2 (by rw [parent_cubeOf (C.m_side_dvd_s hk)]; exact mem_singleton_self _))
  have h1 := Scales.mem_stepStarBonds_of_mem_bondsMeeting (isUnion_cubeSupport C (n + 1) hk c 2) hb hbΩ
  have hbd : b ∈ deviationBonds n hk ((C.s (n + 1) hk).cubeOf x) :=
    Scales.mem_stepStarBonds_of_mem_bondsMeeting ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)) h1
      (Scales.mem_bondsMeeting.2 (hxb.imp (fun h => by rw [← h]; exact hxd) fun h => by rw [← h]; exact hxd))
  refine Label.mem_stepBoundaryBonds_of_mem_deviationBonds σ hLR (mem_inner.2 fun z hz => mem_union_left _ (mem_unionSites.2 ?_)) hbd hbΩ
  -- the cube of `𝗋_{n+1}` of `x` does not lie in `Ω^{∼-1}`, since otherwise `b` would be a bond of `𝖳`
  have hz1 : (C.r (n + 1) hk).cubeOf z = (C.r (n + 1) hk).cubeOf x := by
    rw [← parent_cubeOf (C.s_side_dvd_r hk) z, mem_sites.1 hz, parent_cubeOf (C.s_side_dvd_r hk)]
  rw [hz1]
  refine mem_sdiff.2 ⟨mem_unionSites.1 hx, fun h => CubeSystem.notMem_fluctTestBonds_of_notMem hM hc hb ?_⟩
  exact CubeSystem.deviationBonds_subset_fluctTestBonds (mem_refine.2 (by rw [parent_cubeOf (C.s_side_dvd_r hk)]; exact h)) hbd

end Geometry

namespace BoundaryChangeConstants.LocalisedFieldClose

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {B : BoundaryChangeConstants} {O : OldTestsConstants}
  {eM₁ R₂ : ℕ} (h : B.LocalisedFieldClose O H eM₁ R₂) (hr : B.c_bc ≤ H.cubeTest.r)
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) (hS : S.Hyp B O)

include h hr hS in
/-- **The field `V_n` at the bonds of `𝖲` which are not bonds of the tests of the fluctuation**: `V_n(b) = e^{i g_n A'(b)} V^{(n)}_𝖸(b)` at
`A = Ψ_{n+1}(A')` (Core, `eq:boundary-change`, the weight `ω_b` being one there). -/
theorem stepField_apply_eq {A' : S.unitBonds → LieSpace S.P.hG} (hA' : A' ∈ S.preDomain) {V' : GField G (C.cellNum n)}
    (hV' : S.IsStepField (S.fluct (S.change A')) V') {b : Fin 4 × Site (C.cellNum n)} (hbS : b ∈ S.boundaryBonds)
    (hbT : b ∉ C.fluctTestBonds hk σ.region) : V' b.1 b.2 = fluctuatedField S.g (S.fluct A') S.localisedField b.1 b.2 := by
  have hbU : C.unitBond n hk b ∈ S.unitBonds := ℓ.unitBond_mem_stepUnitBonds σ S.hLR hbS
  have hH := h.normBoundaryFieldLe hr S hS b hbS
  have hh := hS.twentyFour_mul_fieldBound_le
  have hϑ' := hS.toReal_ϑ_le
  have hg := hS.g_pos
  set X := S.fluct A' b with hX
  have hX1 : S.g * ‖val X‖ ≤ 1 / 64 := by
    have h1 : X = A' ⟨_, hbU⟩ := Scales.fluctOnBonds_of_mem _ hbU
    rw [h1]
    exact mul_norm_le_of_mem_boundaryPreDomain hA' _
  have hA : S.fluct (S.change A') b = boundaryShift S.P.hG S.g 1 (S.boundaryField b) X := by
    rw [← boundaryWeight_of_notMem (g := S.g) (ϑ := (H.ϑ n).toReal) (by exact_mod_cast hbT) X]
    exact (Scales.fluctOnBonds_stepBoundaryChange A' hbU).trans (boundaryChange_apply_of_mem hbS)
  have h1 : |S.g| * ‖val X‖ + |(1 : ℝ)| * ‖val (S.boundaryField b)‖ < 1 / 10 := by
    rw [abs_of_pos hg, abs_one, one_mul]
    linarith only [hX1, hH, hh, hϑ']
  have h2 : expChart (S.boundaryField b) =
      H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ := by
    rw [h.boundaryField_eq hr S hS hbS]
    exact expChart_logChart S.P.hG S.P.hr ((h.norm_sub_one_le S hS hbS).trans (half_fieldBound_le hr S hS))
  have hfl : fluctuatedField S.g (S.fluct A') S.localisedField b.1 b.2 = expChart (S.g • X) * S.localisedField b.1 b.2 := fluctuatedField_apply ..
  rw [hV'.apply_of_mem b hbS, hA, expChart_smul_boundaryShift hg.ne' h1, one_smul, h2, hfl]
  group

end BoundaryChangeConstants.LocalisedFieldClose

end WilsonLoop

end CoreLean

end

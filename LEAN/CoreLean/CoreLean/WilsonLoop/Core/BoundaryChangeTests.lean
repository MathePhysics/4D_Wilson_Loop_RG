module

public import CoreLean.WilsonLoop.Core.LocalisedBackground
public import CoreLean.WilsonLoop.Core.BoundaryChangeProp
public import CoreLean.WilsonLoop.Core.StepInnerOuter
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

@[expose] public section

/-!
# The change of variables near the boundary: the existence of the numbers — `prop:boundary-change`

The Core's proof of (i) and of the tests of the deviation in (iii), from the comparison of the localised field `V^{(n)}_𝖸` with `V^{(n)}`
(`lem:localised-background`) and from `lem:old-tests`(iii).

* `BoundaryChangeConstants.LocalisedFieldClose`: the three facts of `lem:localised-background` which the proposition uses.
* `BoundaryChangeConstants.LocalisedFieldClose.boundaryField_eq`: `𝐇^{(n)}(b) = (1/i) log(V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹) ∈ 𝔤` on `𝖲`.
* `BoundaryChangeConstants.LocalisedFieldClose.normBoundaryFieldLe`: (i).
* `BoundaryChangeConstants.LocalisedFieldClose.deviationEqOrLe`: the tests of the deviation in (iii).
* `CubeSystem.cubeSupport_four_subset_of_mem_fluctTestBonds`, `Label.mem_stepBoundaryBonds_of_mem_deviationBonds`: the geometry of the bonds.
* `exists_isBoundaryChangeConstants`: the numbers of the proposition exist.
* `exists_localisedFieldClose`: these facts hold, by `MinimiserConstants.exists_localisedField_close` (`lem:localised-background`).
-/

open Finset MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The numbers of `lem:old-tests` with a smaller `c₈` -/

/-- **The numbers of `lem:old-tests` with a smaller `c₈`**: `C₁₂` and `δ₂` with `c` in place of `c₈`. -/
def OldTestsConstants.withc₈ (O : OldTestsConstants) (c : ℝ) (hc : 0 < c) : OldTestsConstants := { O with c₈ := c, c₈_pos := hc }

section SmallerC₈

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {O : OldTestsConstants} {c : ℝ} {hc : 0 < c}

omit [CompactSpace G.carrier] in
/-- The hypotheses on the numbers hold with a larger `c₈` if they hold with a smaller one. -/
theorem HistoryTests.OldTestsNumbers.of_withc₈ {n : ℕ} (hle : c ≤ O.c₈) (h : H.OldTestsNumbers (O.withc₈ c hc) n) : H.OldTestsNumbers O n :=
  { h with
    ϑ_le := h.ϑ_le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _)
    two_mul_ε_le := h.two_mul_ε_le.trans (ENNReal.ofReal_le_ofReal hle)
    tailBound_mul_le := h.tailBound_mul_le }

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
  {V : Data G C.toScales} {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

omit [CompactSpace G.carrier] in
/-- The hypotheses on the parameters hold with a larger `c₈` if they hold with a smaller one. -/
theorem HistoryTests.OldTestsParams.of_withc₈ (hle : c ≤ O.c₈) (h : H.OldTestsParams (O.withc₈ c hc) ℓ σ hLR W ε) : H.OldTestsParams O ℓ σ hLR W ε :=
  { h with
    le_c₈ := h.le_c₈.trans hle
    tailBound_mul_le := h.tailBound_mul_le }

/-- **`lem:old-tests` with a smaller `c₈`**: the hypotheses are stronger, the bounds are the same. -/
theorem OldTestsConstants.Holds.of_c₈_le {R₂ : ℕ} {B₃ : ℝ} (h : O.Holds H eM₁ R₂ B₃) (hc : 0 < c) (hle : c ≤ O.c₈) : (O.withc₈ c hc).Holds H eM₁ R₂ B₃ where
  plaquetteTest_le n hk ℓ σ Vn hnum := h.plaquetteTest_le n hk ℓ σ Vn (hnum.of_withc₈ hle)
  transport_lt n hk ℓ σ Vn hnum := h.transport_lt n hk ℓ σ Vn (hnum.of_withc₈ hle)
  isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg :=
    h.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε (hnum.of_withc₈ hle) hP ⟨hreg.toOldTestsParams.of_withc₈ hle, hreg.isRegularData⟩
  hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg :=
    h.hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε (hnum.of_withc₈ hle) hT ⟨hreg.toOldTestsParams.of_withc₈ hle, hreg.isRegularData⟩
  bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg :=
    h.bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε (hnum.of_withc₈ hle) hT ⟨hreg.toOldTestsParams.of_withc₈ hle, hreg.isRegularData⟩
  bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg :=
    h.bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε (hnum.of_withc₈ hle) hP ⟨hreg.toOldTestsParams.of_withc₈ hle, hreg.isRegularData⟩

end SmallerC₈

/-! ### The bonds of the tests of the deviation -/

/-- **The deviation is symmetric in the two fields**: `‖X Y⁻¹ - 1‖ = ‖Y X⁻¹ - 1‖` for unitary matrices. -/
theorem bondDeviation_comm {G : GaugeGroup N} {m : ℕ} (V W : GField G m) (b : Fin 4 × Site m) : bondDeviation V W b = bondDeviation W V b := by
  have h : ∀ u : G.carrier, ‖((u⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ).1 - 1‖ = ‖(u : (Matrix (Fin N) (Fin N) ℂ)ˣ).1 - 1‖ := fun u => by
    have h1 : ((u⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ).1 - 1 =
        ((u⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ).1 * -((u : (Matrix (Fin N) (Fin N) ℂ)ˣ).1 - 1) := by
      rw [mul_neg, mul_sub, mul_one, InvMemClass.coe_inv, Units.inv_mul, neg_sub]
    rw [h1, CStarRing.norm_mem_unitary_mul _ (G.unitary _ (Subtype.prop _)), norm_neg]
  have h2 : (V b.1 b.2 * (W b.1 b.2)⁻¹)⁻¹ = W b.1 b.2 * (V b.1 b.2)⁻¹ := by group
  have h3 := h (V b.1 b.2 * (W b.1 b.2)⁻¹)
  rw [h2] at h3
  unfold bondDeviation
  exact congrArg _ (NNReal.coe_injective h3.symm)

namespace CubeSystem

open Blocks

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-- **A cube `□''` which shares a bond of a test with a cube of `Ω^{∼-1}` has `□''^{∼4} ⊆ Ω`** (Core, the proof of `prop:boundary-change`(iii)):
if a bond lies in `(□''^{∼2})^*` and in `(□'^{∼2})^*` for a cube `□'` of `𝗌_{n+1}` in `Ω^{∼-1}`, and `(L + 9) M₂ ≤ M`. -/
theorem cubeSupport_four_subset_of_mem_fluctTestBonds (hM : (C.L + 9) * C.M₂ ≤ C.M) {Ω : Finset (C.r (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) (hbT : b ∈ C.fluctTestBonds hk Ω) :
    cubeSupport C (n + 1) hk c 4 ⊆ (C.r (n + 1) hk).unionSites Ω := by
  obtain ⟨c', hc', hbc'⟩ := Finset.mem_biUnion.1 hbT
  set Q := parent (C.s (n + 1) hk) (C.r (n + 1) hk) c' with hQ
  have hQΩ : Q ∈ shrink 1 Ω := mem_refine.1 hc'
  have hs := C.s_side (j := n + 1) hk
  have hm := C.m_side (j := n + 1) hk
  have hr := C.r_side (j := n + 1) hk
  -- the ends of the bond
  have hends : ∀ d : (C.s (n + 1) hk).Idx, b ∈ deviationBonds n hk d → ∃ q, q ∈ cubeSupport C (n + 1) hk d 2 ∧
      (q = (C.cells n hk.le).centre b.2 ∨ q = (C.cells n hk.le).centre (b.2 + unit _ b.1)) := fun d hd => by
    rcases Scales.mem_bondsMeeting.1 (C.stepStarBonds_subset _ _ _ hd) with h | h
    exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
  obtain ⟨q, hq, hqe⟩ := hends c hb
  obtain ⟨q', hq', hqe'⟩ := hends c' hbc'
  have hstep : dinf ((C.cells n hk.le).centre b.2) ((C.cells n hk.le).centre (b.2 + unit _ b.1)) ≤ C.L ^ n :=
    (dinf_centre_add_unit_le (C.cells n hk.le) b.2 b.1).trans_eq (C.cells_side n hk.le)
  have hqq : dinf q q' ≤ C.L ^ n := by
    rcases hqe with rfl | rfl <;> rcases hqe' with rfl | rfl
    · simp
    · exact hstep
    · rw [dinf_comm]; exact hstep
    · simp
  -- the end in `□'^{∼2}` and the cube of `𝗋_{n+1}` of `□'`
  have hq'Q : dinf q' ((C.r (n + 1) hk).centre Q) ≤ ((C.r (n + 1) hk).side - 1) / 2 + 2 * (C.m (n + 1) hk).side := by
    have h1 : refine (C.m (n + 1) hk) (C.s (n + 1) hk) {c'} ⊆ refine (C.m (n + 1) hk) (C.r (n + 1) hk) {Q} := fun d hd => by
      rw [mem_refine, mem_singleton] at hd ⊢
      rw [hQ, ← hd, ← cubeOf_centre_eq_parent (C.m_side_dvd_s hk), parent_cubeOf (C.s_side_dvd_r hk),
        cubeOf_centre_eq_parent ((C.m_side_dvd_s hk).trans (C.s_side_dvd_r hk))]
    have h2 := unionSites_mono (g := C.m (n + 1) hk) (enlargeIter_mono h1 2) hq'
    rw [unionSites_enlargeIter_refine ((C.m_side_dvd_s hk).trans (C.s_side_dvd_r hk)), singleton_biUnion, mem_siteBox] at h2
    exact h2
  intro x hx
  rw [cubeSupport, unionSites_enlargeIter_refine (C.m_side_dvd_s hk), singleton_biUnion, mem_siteBox] at hx hq
  have h1 : dinf x ((C.r (n + 1) hk).centre Q) ≤ dinf x ((C.s (n + 1) hk).centre c) + (dinf q ((C.s (n + 1) hk).centre c) + (dinf q q' +
      dinf q' ((C.r (n + 1) hk).centre Q))) :=
    (dinf_triangle _ ((C.s (n + 1) hk).centre c) _).trans (Nat.add_le_add_left ((dinf_triangle _ q _).trans
      (Nat.add_le_add (dinf_comm _ _).le (dinf_triangle _ q' _))) _)
  have hLm : C.L ^ n ≤ (C.m (n + 1) hk).side := by
    rw [hm]
    calc C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos (Nat.le_succ n)
      _ ≤ C.M₂ * C.R (n + 1) * C.L ^ (n + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have hsL : (C.s (n + 1) hk).side + 9 * (C.m (n + 1) hk).side ≤ (C.r (n + 1) hk).side := by
    rw [hs, hm, hr]
    calc C.L * C.M₂ * C.R (n + 1) * C.L ^ (n + 1) + 9 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) =
        (C.L + 9) * C.M₂ * (C.R (n + 1) * C.L ^ (n + 1)) := by ring
      _ ≤ C.M * (C.R (n + 1) * C.L ^ (n + 1)) := Nat.mul_le_mul_right _ hM
      _ = C.M * C.R (n + 1) * C.L ^ (n + 1) := by ring
  have h3 : dinf x ((C.r (n + 1) hk).centre Q) ≤ ((C.r (n + 1) hk).side - 1) / 2 + (C.r (n + 1) hk).side * 1 := by
    clear hs hm hr
    refine h1.trans ?_
    have e1 := Nat.div_le_div_right (c := 2) (Nat.sub_le (C.s (n + 1) hk).side 1)
    calc _ ≤ ((C.s (n + 1) hk).side / 2 + 4 * (C.m (n + 1) hk).side) + (((C.s (n + 1) hk).side / 2 + 2 * (C.m (n + 1) hk).side) + ((C.m (n + 1) hk).side +
          (((C.r (n + 1) hk).side - 1) / 2 + 2 * (C.m (n + 1) hk).side))) :=
        Nat.add_le_add (hx.trans (Nat.add_le_add_right e1 _)) (Nat.add_le_add (hq.trans (Nat.add_le_add_right e1 _)) (Nat.add_le_add (hqq.trans hLm) hq'Q))
      _ ≤ _ := by omega
  have h2 : Near 1 ((C.r (n + 1) hk).cubeOf x) Q := near_cubeOf_iff_dinf_centre_le.2 h3
  exact mem_unionSites.2 (mem_shrink.1 hQΩ _ h2.symm)

end CubeSystem

/-- **A bond of a test of the deviation with an end in `Ω_{n+1}` is a bond of `𝖲`** (Core, the proof of `prop:boundary-change`(iii)). -/
theorem Label.mem_stepBoundaryBonds_of_mem_deviationBonds {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) {c : (C.s (n + 1) hk).Idx} (hc : c ∈ (C.s (n + 1) hk).inner σ.newS) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) (hbΩ : b ∈ C.stepBonds hk σ.region) : b ∈ (ℓ.step σ hLR).stepBoundaryBonds n hk := by
  have h1 : b ∈ C.stepStarBonds n hk ((ℓ.step σ hLR).Ω (n + 1)) := by
    rw [ℓ.step_Ω_succ σ hLR]
    exact Scales.mem_stepStarBonds_of_mem_bondsMeeting (isUnion_cubeSupport C (n + 1) hk c 2) hb hbΩ
  have h2 : b ∈ C.bondsMeeting n hk.le ((ℓ.step σ hLR).enlargedS (n + 1) hk) :=
    C.bondsMeeting_mono ((ℓ.step σ hLR).cubeSupport_subset_enlargedS (by rw [ℓ.step_S_succ σ hLR]; exact hc)) (C.stepStarBonds_subset _ _ _ hb)
  show C.fineBond n hk.le b ∈ (ℓ.step σ hLR).boundaryBonds (n + 1)
  rw [Label.boundaryBonds_of_one_le _ (Nat.succ_pos n) hk, C.starBonds_succ]
  exact ⟨⟨b, h1, rfl⟩, ⟨b, h2, rfl⟩⟩

open Blocks in
/-- **`S^{∼2}_{n+1}` is far from the complement of `𝖸`** (Core, the proof of `prop:boundary-change`(i)): a site of `S^{∼2}_{n+1}` is at the
`ℓ^∞`-distance at least `M R_{n+1} a_{n+1} - 3 M₂ R_{n+1} a_{n+1}` from every site outside `𝖸 = Λ_n \ Λ_{n+1}`: the region `Ω_{n+1} ⊇ S_{n+1}`
is at a distance greater than `M R_{n+1} a_{n+1}` from the complement of the outer region, and `Λ_{n+1} ⊆ Ω_{n+1}^{∼-2} \ 𝖱'^∼` is a cube of `𝗋_{n+1}` away from `S_{n+1}`. -/
theorem Label.side_le_dinf_add_of_mem_enlargedS {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) {q z : Site C.size} (hq : q ∈ (ℓ.step σ hLR).enlargedS (n + 1) hk)
    (hz : z ∉ (ℓ.step σ hLR).boundaryRegion n) : (C.r (n + 1) hk).side ≤ dinf q z + 3 * (C.m (n + 1) hk).side := by
  -- a site `q₀` of `S_{n+1}` within `3 M₂ R_{n+1} a_{n+1}`
  obtain ⟨d, hd, hdq⟩ := Cubes.mem_enlargeIter.1 (mem_unionSites.1 hq)
  have h1 : dinf q ((C.m (n + 1) hk).centre d) ≤ ((C.m (n + 1) hk).side - 1) / 2 + (C.m (n + 1) hk).side * 2 := near_cubeOf_iff_dinf_centre_le.1 hdq.symm
  have hq₀ : (C.m (n + 1) hk).centre d ∈ σ.newS := by
    rw [mem_refine, mem_inner] at hd
    have h2 := hd (mem_sites.2 (cubeOf_centre_eq_parent (C.m_side_dvd_s hk) d))
    rwa [ℓ.step_S_succ σ hLR] at h2
  set q₀ := (C.m (n + 1) hk).centre d
  have h3 : (C.r (n + 1) hk).side ≤ dinf q₀ z := by
    rw [mem_boundaryRegion, not_and_or, not_not] at hz
    rcases hz with hz | hz
    · exact (side_lt_dinf_of_notMem_outerRegion (σ.newS_subset_region hq₀) hz).le
    · rw [ℓ.step_Λ_succ] at hz
      rcases mem_union.1 hq₀ with h | h
      · have h4 := (C.r (n + 1) hk).distGE_unionSites (r := 1) (X := ↑σ.region \ shrink 1 ↑σ.region) (Y := σ.newΛ)
          (fun c hc c' hc' hn => (mem_sdiff.1 hc).2 (Cubes.mem_shrink.2 fun c'' hc'' =>
            Cubes.mem_shrink.1 (σ.newΛ_subset_shrink_two hc') c'' (hn.symm.trans hc''))) q₀ h z hz
        omega
      · have h4 := (C.r (n + 1) hk).distGE_unionSites (r := 1) (X := meet (C.s (n + 1) hk) (C.r (n + 1) hk) σ.R) (Y := σ.newΛ)
          (fun c hc c' hc' hn => (mem_sdiff.1 (σ.newΛ_subset_cascadeStart hc')).2 (Cubes.mem_enlarge.2 ⟨c, hc, hn⟩)) q₀
          (((unionSites_mono (Cubes.subset_enlarge σ.R)).trans (unionSites_enlarge_subset_meet (C.s_side_dvd_r hk) σ.R)) h) z hz
        omega
  have h5 := dinf_triangle q₀ q z
  rw [dinf_comm q₀ q] at h5
  omega

/-! ### The localised field near the field of the background -/

namespace BoundaryChangeConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The part of `lem:localised-background` which `prop:boundary-change` uses** (Core), at the numbers `B`, `O`: at every step under the
hypotheses of the proposition,
* the transports `τ_x(U_{n+1})` are trivial at the ends of the bonds of `𝖲`, the configuration `U_{n+1}` being in the axial gauge
  (`lem:boundary-covariance`(ii));
* `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ ½ C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}` on `𝖲` (`eq:localised-background` at the distance `2 M₂ R_{n+1}`);
* `V^{(n)}_𝖸(b) = V_n(b)` at the bonds `b` of the tests of the deviation with no end in `Ω_{n+1}`, which are bonds of the layer `n` of the
  localised sequence with the datum `V_n(b)`;
* `thm:minimiser` holds for the localised sequence on `𝖸`, and the averages of `U_{n+1}` on the bonds of the layers are the data. -/
structure LocalisedFieldClose (B : BoundaryChangeConstants) (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ) : Prop where
  stepTransport_eq_one : ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄ (S : H.BoundaryChangeStep eM₁ R₂ σ), S.Hyp B O →
    ∀ b ∈ S.boundaryBonds,
      (ℓ.step σ S.hLR).toDomainSeq.stepTransport S.P.toBoundaryNumbers n (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn)
          ((C.cells n hk.le).centre b.2) = 1 ∧
        (ℓ.step σ S.hLR).toDomainSeq.stepTransport S.P.toBoundaryNumbers n (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn)
          ((C.cells n hk.le).centre (b.2 + unit _ b.1)) = 1
  bondDeviation_le : ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄ (S : H.BoundaryChangeStep eM₁ R₂ σ), S.Hyp B O →
    ∀ b ∈ S.boundaryBonds,
      bondDeviation (H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn) S.localisedField b ≤ ENNReal.ofReal (B.fieldBound O C (n + 1) S.ε / 2)
  localisedField_eq : ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄ (S : H.BoundaryChangeStep eM₁ R₂ σ), S.Hyp B O →
    ∀ c ∈ S.testCubes, ∀ b ∈ deviationBonds n hk c, b ∉ C.stepBonds hk σ.region → S.localisedField b.1 b.2 = S.Vn b.1 b.2
  /-- `thm:minimiser` holds for the localised sequence of the step on `𝖸`, and the data of `U_𝖸` are regular there. -/
  minimal : ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄ (S : H.BoundaryChangeStep eM₁ R₂ σ), S.Hyp B O →
    2 * C.L ≤ 27 * C.L ^ S.P.eMc ∧ ((ℓ.step σ S.hLR).boundarySeq S.P n hk).ContainsLayerBlocks ((ℓ.step σ S.hLR).boundaryRegion n) ∧
      ((ℓ.step σ S.hLR).boundarySeq S.P n hk).ContainsΩOneBonds ((ℓ.step σ S.hLR).boundaryRegion n) ∧
      (∃ B₃, MinimalOrbit S.P.hr ((ℓ.step σ S.hLR).boundarySeq S.P n hk) ((ℓ.step σ S.hLR).boundaryRegion n) S.P.hG S.P.a₀v S.P.a₁v B₃) ∧
      IsRegularData S.P.hr ((ℓ.step σ S.hLR).boundarySeq S.P n hk) ((ℓ.step σ S.hLR).boundaryRegion n)
        ((ℓ.step σ S.hLR).boundaryData S.P n hk (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn)) S.P.a₁v
  /-- The averages of the minimiser of the step on the bonds of the layers in the support are the data. -/
  average_eq : ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄ (S : H.BoundaryChangeStep eM₁ R₂ σ), S.Hyp B O →
    ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds i hi, (C.cells i hi).centre b.2 ∈ S.W.sites →
      (C.cells i hi).centre (b.2 + unit _ b.1) ∈ S.W.sites →
        fieldAverage C.toScales S.P.hr i hi (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn) b.1 b.2 =
          Data.afterStep H.cubeTest.hr n hk S.V S.Vn i b.1 b.2

end BoundaryChangeConstants

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- The radius of the boundary field is that of the tests. -/
theorem r_eq : S.P.r = H.cubeTest.r := congrArg CubeTestParams.r S.toCubeTestParams_eq

/-- `V^{(n)}` is the average of the order `n` of `U_{n+1}`, formed with the numbers of the boundary field. -/
theorem fieldAverage_stepMinimiser : fieldAverage C.toScales S.P.hr n hk.le (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn) =
    H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn := by
  rw [H.stepEvaluationField_eq]
  have h : ∀ (T T' : CubeTestParams C G) (F : GField G C.size), T = T' → fieldAverage C.toScales T.hr n hk.le F = fieldAverage C.toScales T'.hr n hk.le F := by
    rintro T _ F rfl; rfl
  exact h _ _ _ S.toCubeTestParams_eq

end HistoryTests.BoundaryChangeStep

namespace BoundaryChangeConstants.LocalisedFieldClose

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {B : BoundaryChangeConstants} {O : OldTestsConstants}
  {eM₁ R₂ : ℕ} (h : B.LocalisedFieldClose O H eM₁ R₂) (hr : B.c_bc ≤ H.cubeTest.r) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ) (hS : S.Hyp B O) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ S.boundaryBonds)

include h hS hb in
/-- `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ h/2` on `𝖲`, for the bound `h` of (i). -/
theorem norm_sub_one_le : ‖(((H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) :
    (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ B.fieldBound O C (n + 1) S.ε / 2 := by
  have h1 := h.bondDeviation_le S hS b hb
  rw [bondDeviation, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (B.fieldBound_nonneg O C (n + 1) hS.ε_pos.le) zero_le_two)).1 h1

include hr hS in
/-- `h/2 ≤ r_G`. -/
theorem half_fieldBound_le : B.fieldBound O C (n + 1) S.ε / 2 ≤ S.P.r := by
  have h1 := hS.twentyFour_mul_fieldBound_le
  have h2 : (H.ϑ n).toReal ≤ B.c_bc :=
    ((ENNReal.toReal_le_toReal hS.ϑ_ne_top ENNReal.ofReal_ne_top).2 hS.ϑ_le_cbc).trans_eq (ENNReal.toReal_ofReal B.c_bc_pos.le)
  have h3 := B.fieldBound_nonneg O C (n + 1) hS.ε_pos.le
  rw [S.r_eq]
  linarith only [h1, h2, h3, hr]

include h hr hS hb in
/-- **`eq:boundary-field` on `𝖲`**: `𝐇^{(n)}(b) = (1/i) log(V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹)`, an element of `𝔤`. -/
theorem boundaryField_eq : S.boundaryField b =
    logChart S.P.hG (H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn b.1 b.2 * (S.localisedField b.1 b.2)⁻¹) := by
  have h1 := (h.norm_sub_one_le S hS hb).trans (half_fieldBound_le hr S hS)
  obtain ⟨hm, hp⟩ := h.stepTransport_eq_one S hS b hb
  rw [logChart_eq_proj_smul_logM S.P.hr h1]
  show LieSpace.proj S.P.hG ((ℓ.step σ S.hLR).stepBoundaryField S.P n hk _ b.1 ((C.cells n hk.le).centre b.2)) = _
  rw [Label.stepBoundaryField_fineBond hb, DomainSeq.covariantBoundaryField_eq_boundaryFieldOfFields hm hp, DomainSeq.boundaryFieldOfFields,
    boundaryValue_one_one]
  have h2 : fieldAverage C.toScales S.P.toBoundaryNumbers.hr n hk.le (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn) =
    H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn := S.fieldAverage_stepMinimiser
  rw [congrFun (congrFun h2 b.1) b.2, show (1 / Complex.I : ℂ) = -Complex.I by simp]
  rfl

include h hr in
/-- **`prop:boundary-change`(i)** (Core) from the comparison of the localised field: `‖(1/i) log X‖ ≤ (π/2)‖X - 1‖`. -/
theorem normBoundaryFieldLe : B.NormBoundaryFieldLe O H eM₁ R₂ := fun n ℓ hk σ S hS b hb => by
  have h1 := h.norm_sub_one_le S hS hb
  have h2 := h1.trans (half_fieldBound_le hr S hS)
  rw [h.boundaryField_eq hr S hS hb, val_logChart_eq_smul_logM S.P.hr h2]
  refine (S.P.hr.norm_smul_logM_le (Subtype.prop _) h2).trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
  have h3 := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (div_nonneg (B.fieldBound_nonneg O C (n + 1) hS.ε_pos.le) (by norm_num : (0 : ℝ) ≤ 4))
  linarith only [h3]

include h hr in
/-- **`prop:boundary-change`(iii), the tests of the deviation** (Core), from the comparison of the localised field and `lem:old-tests`(iii). -/
theorem deviationEqOrLe {B₃ : ℝ} (hO : O.Holds H eM₁ R₂ B₃) : B.DeviationEqOrLe O H eM₁ R₂ := fun n ℓ hk σ S hS A' hA' V' hV' c hc b hb => by
  set Vev := H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn with hVev
  by_cases hbΩ : b ∈ C.stepBonds hk σ.region
  swap
  · -- no end in `Ω_{n+1}`: both fields are `V_n`
    have hbT : C.unitBond n hk b ∉ S.unitBonds := fun hbT => hbΩ (Scales.mem_stepStarBonds.1 (Scales.mem_unitStarBonds.1 hbT)).1
    have h0 : S.fluct A' b = 0 := Scales.fluctOnBonds_of_notMem _ hbT
    refine Or.inl (bondDeviation_congr ?_ rfl)
    rw [hV'.apply_of_notMem b hbΩ, fluctuatedField_apply, h.localisedField_eq S hS c hc b hb hbΩ]
    show _ = expChart (S.g • S.fluct A' b) * _
    rw [h0, smul_zero, expChart_zero, one_mul]
  have hbS : b ∈ S.boundaryBonds := Label.mem_stepBoundaryBonds_of_mem_deviationBonds σ S.hLR hc hb hbΩ
  have hbT : C.unitBond n hk b ∈ S.unitBonds := ℓ.unitBond_mem_stepUnitBonds σ S.hLR hbS
  have hH := h.normBoundaryFieldLe hr S hS b hbS
  have hh := hS.twentyFour_mul_fieldBound_le
  have hϑ := hS.toReal_ϑ_pos
  have hϑ' := hS.toReal_ϑ_le
  have hg := hS.g_pos
  set X := S.fluct A' b with hX
  set w := boundaryWeight S.g (H.ϑ n).toReal (↑(C.fluctTestBonds hk σ.region) : Set (Fin 4 × Site (C.cellNum n))) b X with hw
  have hX1 : S.g * ‖val X‖ ≤ 1 / 64 := by
    have h1 : X = A' ⟨_, hbT⟩ := Scales.fluctOnBonds_of_mem _ hbT
    rw [h1]; exact mul_norm_le_of_mem_boundaryPreDomain hA' _
  have hA : S.fluct (S.change A') b = boundaryShift S.P.hG S.g w (S.boundaryField b) X :=
    (Scales.fluctOnBonds_stepBoundaryChange A' hbT).trans (boundaryChange_apply_of_mem hbS)
  have hw0 := boundaryWeight_nonneg S.g (H.ϑ n).toReal (↑(C.fluctTestBonds hk σ.region) : Set (Fin 4 × Site (C.cellNum n))) b X
  have hw1 := boundaryWeight_le_one S.g (H.ϑ n).toReal (↑(C.fluctTestBonds hk σ.region) : Set (Fin 4 × Site (C.cellNum n))) b X
  have hV : V' b.1 b.2 = expChart (S.g • S.fluct (S.change A') b) * Vev b.1 b.2 := hV'.apply_of_mem b hbS
  have hfl : fluctuatedField S.g (S.fluct A') S.localisedField b.1 b.2 = expChart (S.g • X) * S.localisedField b.1 b.2 := fluctuatedField_apply ..
  by_cases hw' : w = 1
  · -- the weight is one: the two fields are equal
    refine Or.inl (bondDeviation_congr ?_ rfl)
    have h1 : |S.g| * ‖val X‖ + |(1 : ℝ)| * ‖val (S.boundaryField b)‖ < 1 / 10 := by
      rw [abs_of_pos hg, abs_one, one_mul]; linarith only [hX1, hH, hh, hϑ']
    have h2 : expChart (S.boundaryField b) = Vev b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ := by
      rw [h.boundaryField_eq hr S hS hbS]
      exact expChart_logChart S.P.hG S.P.hr ((h.norm_sub_one_le S hS hbS).trans (half_fieldBound_le hr S hS))
    rw [hV, hA, hw', expChart_smul_boundaryShift hg.ne' h1, one_smul, h2, hfl]
    group
  -- the weight is below one: the two quantities are small
  right
  have hbTT : b ∈ C.fluctTestBonds hk σ.region := by
    by_contra hn
    exact hw' (boundaryWeight_of_notMem (by exact_mod_cast hn) X)
  have hρ : S.g * ‖val X‖ ≤ 5 / 3 * (H.ϑ n).toReal := by
    by_contra! hn
    refine hw' ?_
    rw [hw, boundaryWeight_of_mem (by exact_mod_cast hbTT)]
    refine boundaryCutoff_eq_one_of_le ?_
    rw [le_div_iff₀ hϑ]
    exact hn.le.trans (mul_le_mul_of_nonneg_left (norm_val_le_boundaryRho X) hg.le)
  have hRef : bondDeviation Vev (S.referenceField c) b ≤ ENNReal.ofReal ((H.ϑ n).toReal / 12) := by
    refine (hO.bondDeviation_cubeReferenceField_le n hk ℓ σ S.hLR S.Vn S.V S.heM₁ S.W S.ε hS.numbers hS.plaquetteTestProduct_ne_zero
      hS.toOldTestsNewRegular c (CubeSystem.cubeSupport_four_subset_of_mem_fluctTestBonds hS.M_le hb hbTT) b hb).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hS.ϑ_ne_top).1 hS.twelve_mul_tailBound_le
    linarith only [h1]
  have hsum : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 * (H.ϑ n).toReal → ENNReal.ofReal x + ENNReal.ofReal y ≤ 2 * H.ϑ n := fun x y hx hy hxy => by
    rw [← ENNReal.ofReal_add hx hy]
    refine (ENNReal.ofReal_le_ofReal hxy).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, hS.ofReal_toReal_ϑ, ENNReal.ofReal_ofNat]
  have hη := B.fieldBound_nonneg O C (n + 1) hS.ε_pos.le
  have hX0 : 0 ≤ S.g * ‖val X‖ := mul_nonneg hg.le (norm_nonneg _)
  constructor
  · refine (bondDeviation_le_add V' Vev (S.referenceField c) b).trans ((add_le_add (bondDeviation_le_of_apply_eq_expChart_mul hV) hRef).trans ?_)
    rw [abs_of_pos hg]
    refine hsum _ _ (mul_nonneg hg.le (norm_nonneg _)) (by linarith only [hϑ]) ?_
    have h1 := norm_val_boundaryShift_sub_le hg hw0 hw1 (H := S.boundaryField b) (X := X) (by linarith only [hX1]) (by linarith only [hH, hh, hϑ'])
    have h2 : ‖val (S.fluct (S.change A') b)‖ ≤ ‖val X‖ + ‖val (boundaryShift S.P.hG S.g w (S.boundaryField b) X) - val X‖ := by
      rw [hA]; exact norm_le_norm_add_norm_sub' _ _
    have h3 := mul_le_mul_of_nonneg_left h2 hg.le
    have h4 : (1 + 256 * (S.g * ‖val X‖)) * ‖val (S.boundaryField b)‖ ≤ 5 * B.fieldBound O C (n + 1) S.ε :=
      mul_le_mul (by linarith only [hX1]) hH (norm_nonneg _) (by norm_num)
    rw [mul_add] at h3
    linarith only [h1, h3, h4, hh, hρ, hϑ]
  · have h1 : bondDeviation S.localisedField Vev b ≤ ENNReal.ofReal (B.fieldBound O C (n + 1) S.ε / 2) := by
      rw [bondDeviation_comm]; exact h.bondDeviation_le S hS b hbS
    refine (bondDeviation_le_add _ S.localisedField (S.referenceField c) b).trans
      ((add_le_add (bondDeviation_le_of_apply_eq_expChart_mul hfl) ((bondDeviation_le_add _ Vev _ b).trans (add_le_add h1 hRef))).trans ?_)
    rw [abs_of_pos hg, ← ENNReal.ofReal_add (by linarith only [hη]) (by linarith only [hϑ])]
    exact hsum _ _ hX0 (by linarith only [hη, hϑ]) (by linarith only [hρ, hh, hϑ])

end BoundaryChangeConstants.LocalisedFieldClose

/-! ### The existence of the numbers -/

section Existence

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- **`lem:localised-background` for the change of variables near the boundary** (Core, the proof of `prop:boundary-change`(i)): for all numbers
`K` of `thm:minimiser` with `M₁` and `R₂` beyond bounds (`exists_isMinimalOrbit` gives such numbers) and every block size `M_c = L^{eMc}` beyond a
bound there are numbers `c > 0`, `C₀`, and a rate `δ > 0`, which depend on `L`, `G`, `K`, and `M_c` only, such that
`LocalisedFieldClose` holds for all numbers `O` with `c₈ ≤ c`, `δ₂ ≤ δ` and all `B` with `C₁₃ ≥ C₀`.

The Core's proof: `lem:localised-background` with `Y = 𝖸` and the localised sequence `{Ω_i ∩ Ω_i(𝖸)}_{i ≤ n+1}`, whose data are regular with the
constant `ε' = 2L²(1 + κ_s) ε̂` on the support `W ⊇ Λ_n ⊇ 𝖸` (`OldTestsNewRegular`); `ε'` is small by the choice of `c₈`.  The bonds of `𝖲` are at the
weighted distance `2 M₂ R_{n+1}` from the boundary of `𝖸`, so that
`‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ 4 K₃ C_c C_s B₃ ε' e^{-δ₂ M₂ R_{n+1}}`.  The rate need not be the rate `δ₂` of `lem:old-tests`. -/
theorem exists_localisedFieldClose [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c C₀ δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (O : OldTestsConstants) (B : BoundaryChangeConstants), O.c₈ ≤ c → O.δ₂ ≤ δ → C₀ ≤ B.C₁₃ →
        ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT, H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
          B.LocalisedFieldClose O H K.eM₁ K.R₂ := by
  obtain ⟨e₀, R₀, H₀⟩ := MinimiserConstants.exists_localisedField_close hr hG L
  refine ⟨e₀, R₀, fun K hK hKe hKR => ?_⟩
  obtain ⟨eMc₀, H₁⟩ := H₀ K hK hKe hKR
  refine ⟨eMc₀, fun eMc heMc₀ => ?_⟩
  obtain ⟨c, C₁, δ, hc, hC₁, hδ, H₂⟩ := H₁ eMc heMc₀
  by_cases hL : 0 < L
  swap
  · exact ⟨1, 0, 1, one_pos, one_pos, fun _ _ _ _ _ C _ hCL => absurd (hCL ▸ C.L_pos) hL⟩
  have hL' : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by exact_mod_cast hL) 2
  refine ⟨c / (5 / 2 * (L : ℝ) ^ 2), 5 * (L : ℝ) ^ 2 * C₁, 2 * δ, by positivity, by positivity, fun O B hOc hOδ hB C H hCL heMc hH => ?_⟩
  subst hCL
  -- the localised minimiser of a step
  have key : ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄ (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ), S.Hyp B O →
      ∀ F, F = H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn →
      (ℓ.step σ S.hLR).toDomainSeq.IsAxialGauge S.P.𝔱 S.P.hr F ∧
      ((∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds i hi, (C.cells i hi).centre b.2 ∈ S.W.sites →
        (C.cells i hi).centre (b.2 + unit _ b.1) ∈ S.W.sites →
          fieldAverage C.toScales S.P.hr i hi F b.1 b.2 = Data.afterStep H.cubeTest.hr n hk S.V S.Vn i b.1 b.2) ∧
        2 * C.L ≤ 27 * C.L ^ S.P.eMc ∧ ((ℓ.step σ S.hLR).boundarySeq S.P n hk).ContainsLayerBlocks ((ℓ.step σ S.hLR).boundaryRegion n) ∧
        ((ℓ.step σ S.hLR).boundarySeq S.P n hk).ContainsΩOneBonds ((ℓ.step σ S.hLR).boundaryRegion n) ∧
        (∃ B₃, MinimalOrbit S.P.hr ((ℓ.step σ S.hLR).boundarySeq S.P n hk) ((ℓ.step σ S.hLR).boundaryRegion n) S.P.hG S.P.a₀v S.P.a₁v B₃) ∧
        IsRegularData S.P.hr ((ℓ.step σ S.hLR).boundarySeq S.P n hk) ((ℓ.step σ S.hLR).boundaryRegion n)
          ((ℓ.step σ S.hLR).boundaryData S.P n hk F) S.P.a₁v) ∧
      ∀ b : Fin 4 × Site (C.cellNum n), b ∈ C.bondsMeeting n hk.le ((ℓ.step σ S.hLR).enlargedS (n + 1) hk) →
        ‖(((S.localisedField b.1 b.2 * (fieldAverage C.toScales S.P.hr n hk.le F b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ B.fieldBound O C (n + 1) S.ε / 2 ∧
        (b ∉ C.bondsMeeting n hk.le ((ℓ.step σ S.hLR).Ω (n + 1)) → S.localisedField b.1 b.2 = fieldAverage C.toScales S.P.hr n hk.le F b.1 b.2) ∧
        (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ S.hLR).boundaryRegion n ∧ (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ S.hLR).boundaryRegion n := by
    intro n ℓ hk σ S hS F hF
    have hT : S.P.toCubeTestParams = K.cubeTestParams hr hG C eMc heMc := S.toCubeTestParams_eq.trans hH
    have hPe : S.P.eMc = eMc := congrArg CubeTestParams.eMc hT
    have hPt : S.P.𝔱 = TransportRule.mean C.toScales S.P.hr S.P.hG := by
      have h : ∀ T T' : CubeTestParams C G, T = T' → TransportRule.mean C.toScales T.hr T.hG = TransportRule.mean C.toScales T'.hr T'.hG := by
        rintro T _ rfl; rfl
      exact S.𝔱_eq.trans (hS.usesMeanTransports.trans (h _ _ S.toCubeTestParams_eq.symm))
    set V' : Data G C.toScales := Data.afterStep H.cubeTest.hr n hk S.V S.Vn with hV'
    have hreg : IsRegularData S.P.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites V' (H.newDataConstant S.ε) := by
      have h : ∀ T T' : CubeTestParams C G, T = T' → IsRegularData T'.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites V' (H.newDataConstant S.ε) →
          IsRegularData T.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites V' (H.newDataConstant S.ε) := by
        rintro T _ rfl h; exact h
      exact h _ _ S.toCubeTestParams_eq hS.isRegularData
    have hF' : F = (axialMinimiser S.P.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites S.P.hG S.P.𝔱 S.P.a₀v S.P.a₁v V').extend V'.background := by
      have h : ∀ T T' : CubeTestParams C G, T = T' → axialMinimiser T.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites T.hG S.P.𝔱 T.a₀v T.a₁v V' =
          axialMinimiser T'.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites T'.hG S.P.𝔱 T'.a₀v T'.a₁v V' := by
        rintro T _ rfl; rfl
      rw [hF, h _ _ S.toCubeTestParams_eq, S.𝔱_eq]
      rfl
    -- the regularity constant
    have hε := hS.ε_pos
    have hκ : 0 ≤ H.κs := hS.numbers.κs_pos.le
    have hn1 : H.newDataConstant S.ε ≤ 5 / 2 * (C.L : ℝ) ^ 2 * S.ε := by
      rw [HistoryTests.newDataConstant]
      refine mul_le_mul_of_nonneg_right ?_ hε.le
      calc 2 * (C.L : ℝ) ^ 2 * (1 + H.κs) ≤ 2 * (C.L : ℝ) ^ 2 * (1 + 1 / 4) := mul_le_mul_of_nonneg_left (by linarith only [hS.numbers.κs_le]) (by positivity)
        _ = 5 / 2 * (C.L : ℝ) ^ 2 := by ring
    have hn0 : 0 ≤ H.newDataConstant S.ε := by rw [HistoryTests.newDataConstant]; positivity
    have hnc : H.newDataConstant S.ε ≤ c := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 5 / 2 * (C.L : ℝ) ^ 2)).1 (hS.le_c₈.trans hOc)
      linarith only [h1, hn1]
    -- the set `𝖸`
    have hYu : ∀ hg : eMc + 1 ≤ C.mT + C.k, (C.grid (eMc + 1) hg).IsUnion ((ℓ.step σ S.hLR).boundaryRegion n) := fun hg => by
      have hdvd : ∀ j (hj : j ≤ n + 1), (C.grid (eMc + 1) hg).side ∣ (C.pi j (hj.trans hk)).side := fun j hj =>
        Scales.grid_side_dvd _ _ (by have := S.P.eMc_add_two_le; omega)
      exact ((ℓ.step σ S.hLR).isUnion_outerRegion n.le_succ (hdvd n n.le_succ) fun _ h1 =>
        (hdvd 1 (by omega)).trans (C.pi_side_dvd_r h1)).sdiff (((ℓ.step σ S.hLR).isUnion_Λ (n + 1) le_rfl).of_dvd (hdvd (n + 1) le_rfl))
    have hYΛ := (ℓ.step σ S.hLR).boundaryRegion_subset n
    have hW : (ℓ.step σ S.hLR).outerRegion n ⊆ S.W.sites := hS.Λ_subset
    obtain ⟨h1, h2, ⟨hs1, hs2, hs3, hs4, hs5⟩, h3⟩ := H₂ (S := C.toScales) rfl (ℓ.step σ S.hLR).toDomainSeq S.P.toBoundaryNumbers (congrArg CubeTestParams.r hT) hPe hPt
      (congrArg CubeTestParams.M₁ hT) (congrArg CubeTestParams.a₀v hT) (congrArg CubeTestParams.a₁v hT) S.W hk
      ((Finset.disjoint_empty_right _).mono_right ((ℓ.step σ S.hLR).Ω_of_lt (n + 2) (by omega)).le) hYu (hYΛ.trans ((ℓ.step σ S.hLR).Λ_subset_Ω n)) (((ℓ.step σ S.hLR).boundaryRegion_subset_outerRegion n).trans hW)
      (fun x x' hx hx' hd => Label.mem_step_Ω_iff_of_dinf_le S.P hx hx' hd) hn0 hnc hreg F hF'
    refine ⟨h1, ⟨fun i hi b hb hb1 hb2 => ?_, hs1, hs2, hs3, ⟨_, hs4⟩, hs5⟩, fun b hb => ?_⟩
    · rw [hF']
      exact h2 i hi b hb hb1 hb2
    have hloc : S.localisedField = (ℓ.step σ S.hLR).toDomainSeq.localisedField S.P.toBoundaryNumbers ((ℓ.step σ S.hLR).boundaryRegion n) n hk
        (fieldAverage C.toScales S.P.hr (n + 1) hk F) (fieldAverage C.toScales S.P.hr n hk.le F) := by rw [hF]; rfl
    rw [hloc]
    -- the distance of the bond from the complement of `𝖸`
    have hstep : Blocks.dinf ((C.cells n hk.le).centre b.2) ((C.cells n hk.le).centre (b.2 + unit _ b.1)) ≤ C.L ^ n :=
      (dinf_centre_add_unit_le (C.cells n hk.le) b.2 b.1).trans_eq (C.cells_side n hk.le)
    have hLn : C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
    have hdist : ∀ q, (q = (C.cells n hk.le).centre b.2 ∨ q = (C.cells n hk.le).centre (b.2 + unit _ b.1)) → ∀ z ∉ (ℓ.step σ S.hLR).boundaryRegion n,
        (C.r (n + 1) hk).side ≤ Blocks.dinf q z + 3 * (C.m (n + 1) hk).side + C.L ^ (n + 1) := fun q hq z hz => by
      obtain ⟨q', hq', hqq⟩ : ∃ q', q' ∈ (ℓ.step σ S.hLR).enlargedS (n + 1) hk ∧ Blocks.dinf q' q ≤ C.L ^ n := by
        rcases Scales.mem_bondsMeeting.1 hb with h | h <;> refine ⟨_, h, ?_⟩ <;> rcases hq with rfl | rfl
        · rw [Blocks.dinf_self]; exact Nat.zero_le _
        · exact hstep
        · rw [Blocks.dinf_comm]; exact hstep
        · rw [Blocks.dinf_self]; exact Nat.zero_le _
      have h4 := Label.side_le_dinf_add_of_mem_enlargedS σ S.hLR hq' hz
      have h5 := Blocks.dinf_triangle q' q z
      omega
    have hnum : 5 * (C.M₂ * C.R (n + 1)) + 2 * C.L ^ (eMc + 2) + 6 ≤ C.M * C.R (n + 1) := by
      have e1 : 12 * (C.M₂ * C.R (n + 1)) ≤ C.M * C.R (n + 1) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (by have := C.three_le_L; omega)).trans hS.M_le)
      have e2 : 50 * C.L ^ (eMc + 2) ≤ C.M * C.R (n + 1) := by
        rw [mul_comm]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right C.L_pos (by have := S.P.eMc_add_two_le; omega)) hS.numbers.fifty_le_R
      have e3 : 0 < C.L ^ (eMc + 2) := pow_pos C.L_pos _
      omega
    have hsides : ∀ q z : Site C.size, (C.r (n + 1) hk).side ≤ Blocks.dinf q z + 3 * (C.m (n + 1) hk).side + C.L ^ (n + 1) →
        (2 * (C.M₂ * C.R (n + 1)) + (2 * C.L ^ (eMc + 2) + 5)) * C.L ^ (n + 1) ≤ Blocks.dinf q z := fun q z h => by
      rw [C.r_side (j := n + 1) hk, C.m_side (j := n + 1) hk] at h
      have h4 := Nat.mul_le_mul_right (C.L ^ (n + 1)) hnum
      have e4 : (5 * (C.M₂ * C.R (n + 1)) + 2 * C.L ^ (eMc + 2) + 6) * C.L ^ (n + 1) =
          (2 * (C.M₂ * C.R (n + 1)) + (2 * C.L ^ (eMc + 2) + 5)) * C.L ^ (n + 1) + 3 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) + C.L ^ (n + 1) := by ring
      omega
    have hin : ∀ q, (q = (C.cells n hk.le).centre b.2 ∨ q = (C.cells n hk.le).centre (b.2 + unit _ b.1)) → q ∈ (ℓ.step σ S.hLR).boundaryRegion n := fun q hq => by
      by_contra h
      have h4 := hsides q q (hdist q hq q h)
      rw [Blocks.dinf_self] at h4
      have h5 : 0 < (2 * (C.M₂ * C.R (n + 1)) + (2 * C.L ^ (eMc + 2) + 5)) * C.L ^ (n + 1) := Nat.mul_pos (by omega) (pow_pos C.L_pos _)
      omega
    obtain ⟨h4, h5⟩ := h3 b (2 * ((C.M₂ : ℝ) * C.R (n + 1))) (by positivity) fun z hz => by
      have := hsides _ z (hdist _ (Or.inl rfl) z hz)
      exact_mod_cast this
    refine ⟨h4.trans ?_, h5, hin _ (Or.inl rfl), hin _ (Or.inr rfl)⟩
    rw [BoundaryChangeConstants.fieldBound]
    have h6 : Real.exp (-δ * (2 * ((C.M₂ : ℝ) * C.R (n + 1)))) ≤ Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1))) := by
      refine Real.exp_le_exp.2 ?_
      have h7 := mul_le_mul_of_nonneg_right hOδ (by positivity : 0 ≤ (C.M₂ : ℝ) * C.R (n + 1))
      linarith only [h7]
    calc C₁ * (Real.exp (-δ * (2 * ((C.M₂ : ℝ) * C.R (n + 1)))) * H.newDataConstant S.ε)
        ≤ C₁ * (Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1))) * (5 / 2 * (C.L : ℝ) ^ 2 * S.ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h6 hn1 hn0 (Real.exp_nonneg _)) hC₁.le
      _ = 5 * (C.L : ℝ) ^ 2 * C₁ * (S.ε * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)))) / 2 := by ring
      _ ≤ B.C₁₃ * (S.ε * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)))) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) zero_le_two
      _ = _ := by ring
  constructor
  · intro n ℓ hk σ S hS b _
    obtain ⟨h1, -⟩ := key S hS _ rfl
    have h2 : ∀ x, (ℓ.step σ S.hLR).toDomainSeq.stepTransport S.P.toBoundaryNumbers n (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn) x = 1 := fun x => by
      by_cases hx : x ∈ (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1)
      · rw [DomainSeq.stepTransport_of_mem hx]
        refine h1 x n ?_
        by_contra h
        exact (Finset.mem_sdiff.1 ((ℓ.step σ S.hLR).toDomainSeq.mem_sdiff_sc x)).2 ((ℓ.step σ S.hLR).toDomainSeq.Ω_anti (by omega) hx)
      · exact DomainSeq.stepTransport_of_notMem hx
    exact ⟨h2 _, h2 _⟩
  · intro n ℓ hk σ S hS b hb
    obtain ⟨-, -, h3⟩ := key S hS _ rfl
    have hb2 : b ∈ C.bondsMeeting n hk.le ((ℓ.step σ S.hLR).enlargedS (n + 1) hk) := by
      have h4 : C.fineBond n hk.le b ∈ (ℓ.step σ S.hLR).boundaryBonds (n + 1) := hb
      rw [Label.boundaryBonds_of_one_le _ (Nat.succ_pos n) hk] at h4
      obtain ⟨b', hb', he⟩ := h4.2
      rwa [← C.fineBond_injective n hk.le he]
    rw [bondDeviation_comm, ← S.fieldAverage_stepMinimiser, bondDeviation, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (h3 b hb2).1
  · intro n ℓ hk σ S hS c hc b hb hbΩ
    obtain ⟨-, h2, h3⟩ := key S hS _ rfl
    have hb2 : b ∈ C.bondsMeeting n hk.le ((ℓ.step σ S.hLR).enlargedS (n + 1) hk) :=
      C.bondsMeeting_mono ((ℓ.step σ S.hLR).cubeSupport_subset_enlargedS (by rw [ℓ.step_S_succ σ S.hLR]; exact hc)) (C.stepStarBonds_subset _ _ _ hb)
    obtain ⟨-, h4, h5, h6⟩ := h3 b hb2
    have hbΩ' : b ∉ C.bondsMeeting n hk.le ((ℓ.step σ S.hLR).Ω (n + 1)) := by rw [ℓ.step_Ω_succ σ S.hLR]; exact hbΩ
    have hΛ := (ℓ.step σ S.hLR).boundaryRegion_subset n
    have hW : (ℓ.step σ S.hLR).outerRegion n ⊆ S.W.sites := hS.Λ_subset
    refine (h4 hbΩ').trans ((h2.1 n hk.le b ((ℓ.step σ S.hLR).toDomainSeq.mem_layerBonds.2 ⟨Or.inl ((ℓ.step σ S.hLR).Λ_subset_Ω n (hΛ h5)),
      fun h => hbΩ' (Scales.mem_bondsMeeting.2 (Or.inl h)), fun h => hbΩ' (Scales.mem_bondsMeeting.2 (Or.inr h))⟩) (hW ((ℓ.step σ S.hLR).boundaryRegion_subset_outerRegion n h5)) (hW ((ℓ.step σ S.hLR).boundaryRegion_subset_outerRegion n h6))).trans (by rw [Data.afterStep_self]))
  · intro n ℓ hk σ S hS
    exact (key S hS _ rfl).2.1.2
  · intro n ℓ hk σ S hS
    exact (key S hS _ rfl).2.1.1

/-- **`prop:boundary-change`** (Core): for numbers `K` of `thm:minimiser` with `M₁` and `R₂` beyond bounds, every block size `M_c` beyond a bound, and numbers `O` of `lem:old-tests`, there are a smaller
`c₈`, a smaller rate `δ₂`, and numbers `c_bc > 0`, `C₁₃` of the proposition at these numbers (`MinimiserConstants.IsBoundaryChangeConstants`).
Here `c_bc = min(1/64, r_G)` and `C₁₃` is the largest of the constant of (i), the constant of (ii)
(`exists_isDiffeomorphOn_boundaryChange`), and `24`; the localised minimal field is close to the minimiser with these numbers (`exists_localisedFieldClose`).
The numbers depend on `G`, `r_G`, `L`, `K`, and `M_c` only. -/
theorem exists_isBoundaryChangeConstants [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∀ O : OldTestsConstants, K.IsOldTestsConstants hr hG eMc O →
      ∃ O' : OldTestsConstants, O'.c₈ ≤ O.c₈ ∧ O'.C₁₂ = O.C₁₂ ∧ O'.δ₂ ≤ O.δ₂ ∧ K.IsOldTestsConstants hr hG eMc O' ∧
        ∃ B : BoundaryChangeConstants, K.IsBoundaryChangeConstants hr hG eMc O' B ∧ B.c_bc ≤ r ∧
          ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT, H.cubeTest = K.cubeTestParams hr hG C eMc heMc → B.LocalisedFieldClose O' H K.eM₁ K.R₂ := by
  obtain ⟨e₀, R₀, hloc0⟩ := exists_localisedFieldClose hr hG L
  refine ⟨e₀, R₀, fun K hK he₀ hR₀ => ?_⟩
  obtain ⟨eMc₀, h0⟩ := hloc0 K hK he₀ hR₀
  refine ⟨eMc₀, fun eMc heMc O hO => ?_⟩
  obtain ⟨c, C₀, δ, hc, hδ, hloc⟩ := h0 eMc heMc
  obtain ⟨K', -, hK'⟩ := exists_isDiffeomorphOn_boundaryChange.{0}
  let O' : OldTestsConstants := (O.withc₈ (min O.c₈ c) (lt_min O.c₈_pos hc)).withδ₂ (min O.δ₂ δ) (lt_min O.δ₂_pos hδ)
  have hO' : K.IsOldTestsConstants hr hG eMc O' := fun C H hL he hP =>
    ((hO C H hL he hP).of_c₈_le (lt_min O.c₈_pos hc) (min_le_left _ _)).of_δ₂_le (lt_min O.δ₂_pos hδ) (min_le_left _ _)
  refine ⟨O', min_le_left _ _, rfl, min_le_left _ _, hO', ?_⟩
  let B : BoundaryChangeConstants := ⟨min (1 / 64) r, max C₀ (max K' 24), lt_min (by norm_num) hr.pos, min_le_left _ _,
    (le_max_right _ _).trans (le_max_right _ _)⟩
  have hclose := hloc O' B (min_le_right _ _) (min_le_right _ _) (le_max_left _ _)
  refine ⟨B, fun C H hL he hP => ?_, min_le_right _ _, hclose⟩
  have hB : B.LocalisedFieldClose O' H K.eM₁ K.R₂ := hclose C H hL he hP
  have hrH : B.c_bc ≤ H.cubeTest.r := by rw [hP]; exact min_le_right _ _
  have hi := hB.normBoundaryFieldLe hrH
  refine ⟨hi, fun n _ _ _ S hS ↦ ?_, hB.deviationEqOrLe hrH (hO' C H hL he hP)⟩
  -- (ii) from (i) and `exists_isDiffeomorphOn_boundaryChange`
  have hη := B.fieldBound_nonneg O' C (n + 1) hS.ε_pos.le
  refine hK' hS.g_pos hS.toReal_ϑ_pos hS.toReal_ϑ_le (fun t ht ↦ hi S hS _ ht) ?_
  exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hη).trans
    hS.C₁₃_mul_fieldBound_le_toReal

end Existence

end WilsonLoop

end CoreLean

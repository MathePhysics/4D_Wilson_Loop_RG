module

public import CoreLean.WilsonLoop.Core.StepOldBackground
public import CoreLean.WilsonLoop.Core.StepAxialGauge
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.BoundaryDefined
public import CoreLean.WilsonLoop.Core.SupportFieldCast

@[expose] public section

/-!
# The data of a step at a small fluctuation field are regular

Core, the proof of `lem:step-term`: the identity of the localised action is used at every small field `A` of the inner integral. The data of the old label with the field `V_n(A)` of the step are near the
averages of the background `U_{n+1}`: below the order `n` they are its averages, and at the order `n` they are `e^{iB'(A)}V^{(n)}`. So they are regular (`exists_isRegularData_of_fieldAverage_close`),
and the old background is minimal for them (`isMinimal_oldBackground`).

* `IsRegularData.background_mem_regularFields`: a regular datum of the order `0` is a regular field, if the sequence has no domain `Ω_1`.
* `HistoryTests.BoundaryChangeStep.exists_isRegularData_fieldData`: the data are regular with a multiple of the constant of the background and of the bound of `B'(A)`.
* `HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground`: the old background is minimal for these data and in the axial gauge, and the data are regular.
-/

open Matrix Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace Blocks LatticePaths
open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedUnit RetainedGauge RetainedVariational RelativeAverage WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A regular datum of the order `0` is a regular field**, if the sequence has no domain `Ω_1`: its plaquettes are those of the datum, and they bound the current. -/
theorem IsRegularData.background_mem_regularFields {r : ℝ} {hr : G.IsLogRadius r} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} (hD : D.Ω 1 = ∅)
    {W : Finset (Site S.size)} {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hV : IsRegularData hr D W V ε) (hs : Real.sqrt N * ε ≤ 1 / 48) :
    SupportField.restrict W V.background ∈ regularFields D W hG (14 * N * ε) := by
  have h0 : ∀ x : Site S.size, x ∉ D.Ω 1 := fun x hx => Finset.notMem_empty x (hD ▸ hx)
  have hp : ∀ p ∈ plaquettesIn (W \ D.Ω 1), (plaqDev V.background p : ℝ) ≤ ε := by
    rintro ⟨x, ν, ρ⟩ hp
    obtain ⟨-, h2⟩ := mem_plaquettesIn.1 hp
    have h3 : DomainSeq.plaqCornerSites 0 (Nat.zero_le S.k) (x.cast S.cellNum_zero.symm, ν, ρ) ⊆ W := by
      intro z hz
      have h4 : z ∈ plaqCorners x ν ρ := by
        have e0 : ∀ y : Site S.size, (S.cells 0 (Nat.zero_le S.k)).centre (y.cast S.cellNum_zero.symm) = y := fun y => S.centre_cells_zero_cast y
        have e1 : ∀ (y : Site S.size) (μ : Fin 4), (S.cells 0 (Nat.zero_le S.k)).centre (y.cast S.cellNum_zero.symm + unit _ μ) = y + unit _ μ := fun y μ => S.centre_cells_zero_cast_add_unit y μ
        have e2 : (S.cells 0 (Nat.zero_le S.k)).centre (x.cast S.cellNum_zero.symm + unit _ ν + unit _ ρ) = x + unit _ ν + unit _ ρ :=
          (congrArg (fun w => (S.cells 0 (Nat.zero_le S.k)).centre (w + unit _ ρ)) (Site.cast_add_unit S.cellNum_zero.symm x ν).symm).trans (e1 _ ρ)
        rcases Finset.mem_insert.1 hz with h | hz
        · exact (h.trans (e0 x)) ▸ mem_plaqCorners_self x ν ρ
        rcases Finset.mem_insert.1 hz with h | hz
        · rw [h.trans (e1 x ν)]; simp [plaqCorners]
        rcases Finset.mem_insert.1 hz with h | hz
        · rw [h.trans (e1 x ρ)]; simp [plaqCorners]
        · rw [(Finset.mem_singleton.1 hz).trans e2]; simp [plaqCorners]
      exact (Finset.mem_sdiff.1 (h2 h4)).1
    have h5 := (hV.isInteriorRegular hr hε) 0 (Nat.zero_le _) (x.cast S.cellNum_zero.symm, ν, ρ) (fun z hz => Finset.mem_sdiff.2 ⟨by rw [D.Ω_zero]; exact Finset.mem_univ z, h0 z⟩) h3
    rwa [← plaqDev_cast_apply_cast S.cellNum_zero (V 0), Site.cast_symm_cast] at h5
  have h := restrict_extend_mem_regularFields (hr := hr) (D := D) (W := ∅) (Y := W) (U := 1) hG (α := 0) (β := ε) le_rfl hε (one_mem_regularFields le_rfl)
    (fun j hj b _ h1 _ => absurd h1 (Finset.notMem_empty _)) (fun x hx => absurd hx (h0 x)) hp (by rwa [zero_add])
  rw [zero_add] at h
  have e1 : (1 : SupportField G (∅ : Finset (Site S.size))).extend V.background = V.background := by
    funext μ x
    exact SupportField.extend_of_notMem _ _ fun h1 => absurd (mem_bondsIn.1 h1).1 (Finset.notMem_empty _)
  rwa [e1] at h

/-- **The data of a step at a small fluctuation field are regular** on every support of the old label in the support of the step, with the constant `C₂ε` if the plaquettes of the background are
bounded with `a`, `2L²a ≤ ε`, `4‖B'(A)‖ ≤ ε`, and `ε ≤ r₂`. -/
theorem HistoryTests.BoundaryChangeStep.exists_isRegularData_fieldData {r : ℝ} (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ r₂ C₂ : ℝ, 0 < r₂ ∧ 1 ≤ C₂ ∧ ∀ {C : CubeSystem} {H : HistoryTests C G}, C.L = L → H.cubeTest.r = r → ∀ {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
      (S : H.BoundaryChangeStep eM₁ R₂ σ) {m : ℕ} {hm : m ≤ C.mT + C.k} {R₃ : ℕ} (W' : ℓ.toDomainSeq.Support m hm R₃), 1 ≤ m → 6 ≤ R₃ → W'.sites ⊆ S.W.sites → ∀ {a b ε : ℝ}, 0 ≤ a →
      SupportField.restrict S.W.sites S.background ∈ regularFields (ℓ.step σ S.hLR).toDomainSeq S.W.sites H.cubeTest.hG a →
      SupportField.restrict S.W.sites S.background ∈ fieldsWithData H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) →
      ∀ {A : S.unitBonds → LieSpace S.P.hG}, ‖S.moveField A‖ ≤ b → b ≤ 1 / 16 → 2 * ((C.L : ℝ) ^ 2 * a) ≤ ε → 4 * b ≤ ε → ε ≤ r₂ →
      IsRegularData H.cubeTest.hr ℓ.toDomainSeq W'.sites (S.fieldData A) (C₂ * ε) := by
  obtain ⟨r₂, C₂, hr₂, hC₂, Hreg⟩ := DomainSeq.exists_isRegularData_of_fieldAverage_close hG hr L
  refine ⟨r₂, C₂, hr₂, hC₂, ?_⟩
  intro C H hL hrr eM₁ R₂ n ℓ hk σ S m hm R₃ W' hm1 hR₃ hW a b ε ha hU hUV A hb hb1 hεa hεb hε
  subst hrr
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hbg : (SupportField.restrict S.W.sites S.background).extend (Data.afterStep H.cubeTest.hr n hk S.V S.Vn).background = S.background := by
    rw [background, HistoryTests.stepMinimiser, stepBackgroundField, SupportField.restrict_extend]
  have hΩ : (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1) = (C.r (n + 1) hk).unionSites σ.region := by
    rw [ℓ.toDomainSeq_step_Ω S.hLR σ, Function.update_self]
  have ht : ((ℓ.step σ S.hLR).toDomainSeq.truncate n) = ℓ.toDomainSeq := ℓ.truncate_toDomainSeq_step σ S.hLR
  refine Hreg hL C.two_mul_L_le_mul_pow_eM (D := (ℓ.step σ S.hLR).toDomainSeq) (D' := ℓ.toDomainSeq) (fun i => by rw [← ht]; exact (ℓ.step σ S.hLR).toDomainSeq.truncate_Ω_subset n i) W' hm1 hR₃ hW ha
    (U := SupportField.restrict S.W.sites S.background) hU.1 (Data.afterStep H.cubeTest.hr n hk S.V S.Vn).background (S.fieldData A) (β := 2 * b) (by positivity) ?_ hεa (by linarith only [hεb]) hε
  intro j hj b' hb' h1 h2
  have h1' := hW h1
  have h2' := hW h2
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · -- below the order `n` the data are the averages
    rw [← ht] at hb'
    have h := ((ℓ.step σ S.hLR).toDomainSeq.truncate n).mem_layerBonds.1 hb'
    rw [DomainSeq.truncate_Ω_of_le hjn.le, DomainSeq.truncate_Ω_of_le (Nat.succ_le_of_lt hjn)] at h
    rw [hUV j hj b' ((ℓ.step σ S.hLR).toDomainSeq.mem_layerBonds.2 h) h1' h2', Data.afterStep_of_lt hjn, S.fieldData_of_ne A hjn.ne, sub_self, norm_zero]
    positivity
  · -- at the order `n` they are moved by `B'(A)`
    rw [S.fieldData_self A, S.stepField_eq_blockField A]
    by_cases hbs : (b'.1, b'.2) ∈ C.stepBonds hk σ.region
    · rw [S.blockField_apply_of_mem hbs, GField.coe_move_apply, S.evaluationField_eq, hbg]
      have hu := G.unitary _ (fieldAverage C.toScales H.cubeTest.hr j hk.le S.background b'.1 b'.2).2
      have e1 := LatticeKappa.norm_mul_inv_sub_one'' (g := expU (Complex.I • S.moveField A b'.1 b'.2) * ((fieldAverage C.toScales H.cubeTest.hr j hk.le S.background b'.1 b'.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) hu
      rw [mul_inv_cancel_right] at e1
      have hBn : ‖S.moveField A b'.1 b'.2‖ ≤ b := ((norm_le_pi_norm (S.moveField A b'.1) b'.2).trans (norm_le_pi_norm (S.moveField A) b'.1)).trans hb
      have e2 := RetainedSmallField.norm_exp_sub_one_le_two (x := Complex.I • S.moveField A b'.1 b'.2) (by rw [norm_smul, Complex.norm_I, one_mul]; linarith only [hBn, hb1])
      rw [norm_smul, Complex.norm_I, one_mul] at e2
      rw [norm_sub_rev, ← e1]
      exact e2.trans (by linarith only [hBn])
    · have h := ℓ.toDomainSeq.mem_layerBonds.1 hb'
      rw [← ht, DomainSeq.truncate_Ω_of_le le_rfl] at h
      have h' : ∀ x, x ∈ (ℓ.step σ S.hLR).toDomainSeq.Ω (j + 1) → x ∈ (C.r (j + 1) hk).unionSites σ.region := fun x hx ↦ hΩ ▸ hx
      rw [S.blockField_apply_of_notMem hbs, hUV j hj b' ((ℓ.step σ S.hLR).toDomainSeq.mem_layerBonds.2
        ⟨h.1, fun h1 ↦ hbs (C.mem_stepBonds.2 (Or.inl (h' _ h1))), fun h1 ↦ hbs (C.mem_stepBonds.2 (Or.inr (h' _ h1)))⟩) h1' h2', Data.afterStep_self, sub_self, norm_zero]
      positivity
  · -- the old label has no bonds above the order `n`
    have h := (ℓ.toDomainSeq.mem_layerBonds.1 hb').1
    have h0 : ℓ.toDomainSeq.Ω j = ∅ := ℓ.Ω_of_lt j hjn
    rw [h0] at h
    exact (h.elim (Finset.notMem_empty _) (Finset.notMem_empty _)).elim

/-- **The old background at a small fluctuation field** is minimal for the data `V_n(A)` on the support of the step, and in the axial gauge, and these data are regular, for the numbers of `thm:minimiser`: there are constants `r₂`, `C₂`
such that this holds if `2L²B₃ε₁ ≤ ε`, `4‖B'(A)‖ ≤ ε`, `ε ≤ r₂`, `C₂ε ≤ a^v_1`, and `14NC₂ε ≤ a^v_0`. -/
theorem HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground {r : ℝ} {L : ℕ} (hG : G.LieInput) (hr : G.IsLogRadius r) :
    ∃ r₂ C₂ : ℝ, 0 < r₂ ∧ 1 ≤ C₂ ∧ ∀ {C : CubeSystem} {H : HistoryTests C G} {K : MinimiserConstants G r L} {eMc : ℕ}, H.MinimiserSetting K hr hG eMc → H.cubeTest.r = r →
      H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG → ∀ {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)
      {B₃ εBF cloc ε₁ : ℝ} {mc mw RW : ℕ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))},
      S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n mc mw RW ΩD →
      (n ≠ 0 → S.W.sites = ℓ.supportPlus) → ∀ {A : S.unitBonds → LieSpace S.P.hG} {b ε : ℝ}, ‖S.moveField A‖ ≤ b → b ≤ 1 / 16 → 2 * ((C.L : ℝ) ^ 2 * (B₃ * ε₁)) ≤ ε → 4 * b ≤ ε → ε ≤ r₂ →
      C₂ * ε ≤ H.cubeTest.a₁v → Real.sqrt N * (C₂ * ε) ≤ 1 / 48 → 14 * N * (C₂ * ε) ≤ H.cubeTest.a₀v →
      IsMinimal H.cubeTest.hr ℓ.toDomainSeq S.W.sites H.cubeTest.hG H.cubeTest.a₀v (S.fieldData A) (SupportField.restrict S.W.sites (S.oldBackground A)) ∧
        ℓ.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr (S.oldBackground A) ∧
        IsRegularData H.cubeTest.hr ℓ.toDomainSeq S.W.sites (S.fieldData A) (C₂ * ε) := by
  obtain ⟨r₂, C₂, hr₂, hC₂, Hreg⟩ := exists_isRegularData_fieldData hG hr L
  refine ⟨r₂, C₂, hr₂, hC₂, ?_⟩
  intro C H K eMc hs hrr h𝔱 n ℓ hk σ S B₃ εBF cloc ε₁ mc mw RW ΩD hst hW A b ε hb hb1 hεa hεb hε h1 h2 h3
  have hε0 : 0 ≤ ε := by linarith only [hεb, (norm_nonneg _).trans hb]
  have hC₂ε : 0 ≤ C₂ * ε := mul_nonneg (zero_le_one.trans hC₂) hε0
  obtain ⟨-, hmin, -, hU⟩ := S.background_facts h𝔱 hst
  let W' : ℓ.toDomainSeq.Support K.eM₁ _ K.R₂ := ⟨S.W.sites, S.W.isUnion, fun x y hy h => S.W.mem_of_dinf_le x y (ℓ.Ω_subset_step_Ω σ S.hLR 1 hy) h⟩
  have hreg : IsRegularData H.cubeTest.hr ℓ.toDomainSeq S.W.sites (S.fieldData A) (C₂ * ε) :=
    Hreg hs.L_eq hrr S W' (one_le_two.trans K.two_le_eM₁) (le_trans (by have := K.one_lt_L; omega) K.twentyOne_mul_le_R₂) subset_rfl
      (mul_nonneg (zero_le_one.trans hst.one_le_B₃) hst.nonneg) hU hmin.1.2 hb hb1 hεa hεb hε
  have hyp := hs.minimiserHyp hs.eMc_le_eM ℓ.toDomainSeq W'
  have hyp' : n ≠ 0 → ℓ.toDomainSeq.MinimiserHyp H.cubeTest.hr ℓ.supportPlus H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ := fun hn => hW hn ▸ hyp
  have hreg' : n ≠ 0 → IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus (S.fieldData A) H.cubeTest.a₁v := fun hn => hW hn ▸ hreg.mono h1
  refine ⟨S.isMinimal_oldBackground hW (fun hn => (hyp' hn).containsLayerBlocks) (fun hn => (hyp' hn).minimalOrbit) hyp.a₁v_nonneg hyp.a₀v_nonneg hyp.a₀v_le hreg' fun hn => ?_,
    S.isAxialGauge_oldBackground h𝔱 (fun hn => (hyp' hn).containsLayerBlocks) (fun hn => (hyp' hn).minimalOrbit) hyp.a₁v_nonneg hyp.a₀v_nonneg hyp.a₀v_le hreg', hreg⟩
  exact regularFields_mono h3 (hreg.background_mem_regularFields H.cubeTest.hG (ℓ.Ω_of_lt 1 (by omega)) hC₂ε h2)

end WilsonLoop

end CoreLean

end

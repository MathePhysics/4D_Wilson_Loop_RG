module

public import CoreLean.CoverPolarisation
public import CoreLean.WilsonLoop.Core.CoefficientOfForm
public import CoreLean.WilsonLoop.Core.DomainChangeFamily
public import CoreLean.WilsonLoop.Core.FamilyTotalCovariant
public import CoreLean.WilsonLoop.Core.StepDensity
public import CoreLean.WilsonLoop.Proof.CellEnergy
public import CoreLean.WilsonLoop.Proof.FamilyTotalSetting

/-!
# The covariance and the coefficient of the first family of a frame

Core (`BALABAN_CORE.tex`), `def:regular-terms`(iv), `def:reference-coefficient`: the regular terms of the first family of a density of the construction are covariant, and their coefficients are reference coefficients. Both statements are made for a frame over its reference sequence. Here they are
brought into the form in which they are used for the sums of the cells (`lem:cell-energy`): for the total of the family at the minimal configurations of the torus.

* `polBeta_eq_sum_polK_zero_one`: the moment in the directions `1, 2` is the one in the directions `0, 1`.
* `StepFrame.IsCoefficient.isRefCoeff`: a reference coefficient of a frame is a coefficient of the total.
* `StepFrame.exists_isCovariantFamily`: a covariant family of a frame has a covariant total.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational Polarisation _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Moment

variable {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} {m : ℕ}

/-- **The coefficient of a covariant polarisation in the directions `0, 1`** (Core `prop:polarisation`(ii)): the moment of the kernel in the directions `1, 2` is the one in the directions `0, 1`. -/
theorem polBeta_eq_sum_polK_zero_one [CompactSpace G.carrier] [NeZero m] (hsimple : SimpleLie hG) (hm : nn (hS S) S.mT S.k j = m) {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} (han : AnalyticAt ℂ (polPhi S c E) 0)
    {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : ∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (hcov : ∀ h : LatticeSymm m, ∀ᶠ B in 𝓝 (0 : Fin 4 × Site m → LieSpace hG), polPhi S c E (zoneField S Q hj hm (h.fieldEquiv (LieSpace hG) B)) = polPhi S c E (zoneField S Q hj hm B)) :
    Cover.polBeta S Q hj P = ∑ x, polK S Q hj P 0 1 x * ((nc x 0 : ℂ) * (nc x 1 : ℂ)) := by
  have hε : IsSign (fun _ : Fin 4 => (1 : ℤ)) := fun _ => Or.inl rfl
  symm
  refine Fintype.sum_equiv (rT (fun _ => 1) hε (finRotate 4) (shiftv (fun _ => 1) (finRotate 4) 0 1)) _ _ fun x => ?_
  have h1 : ∀ i, nc (rT (n := nn (hS S) S.mT S.k j) (fun _ => 1) hε (finRotate 4) (shiftv (fun _ => 1) (finRotate 4) 0 1) x) i = nc x ((finRotate 4).symm i) := fun i => by
    simp [nc, rT, shiftv]
  rw [polK_eq_rT hsimple hm han hP hcov hε (finRotate 4) 0 1 x, h1, h1, Int.cast_one, one_mul, one_mul]
  rfl

end Moment

variable [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The two forms of a family of regular terms on the torus agree at the points of the lattice of its scale.** -/
theorem toTermFamily_levelPoint {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)) {j : ℕ} (hj : j + 1 ≤ C.k) (X : Set (Tor (ellT C.L C.mT)))
    (q : RetainedSmallField.PairOn (N := N) C.seqDom X) (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))) :
    (E (j + 1) hj).toTermFamily X q (levelPoint C.seqDom (j + 1) y) = regularTermFamily D E (j + 1) X q (levelPoint C.seqDom (j + 1) y) := by
  have h1 : regularTermFamily D E (j + 1) = C.domainTerm D hj fun F q z ↦ Function.extend (fun c ↦ C.emb ((C.cells (j + 1) hj).centre c)) (E (j + 1) hj F q) 0 z := dite_eq_left hj
  have hinj : Function.Injective fun c ↦ C.emb ((C.cells (j + 1) hj).centre c) := Scales.emb_injective.comp CubeGrid.centre_injective
  rw [h1, ← emb_centre_levelCell (hn := hj) y]
  by_cases h : IsLocDomain C.seqDom (j + 1) X
  · refine (dite_eq_left h).trans (Eq.trans ?_ (dite_eq_left h).symm)
    refine Eq.trans ?_ (hinj.extend_apply _ _ _).symm
    exact congrArg _ (C.siteAt_emb_centre hj _)
  · have h2 : ∀ {R' : ℕ} [NeZero R'] (D' : DomainSeq C.toScales C.eM C.eM_le_mT R') f z, C.domainTerm (N := N) D' hj f X q z = 0 := fun _ _ _ => dite_eq_right h
    exact (h2 _ _ _).trans (h2 _ _ _).symm

variable [ConnectedSpace G.carrier]

/-- **A reference coefficient of a family of a frame is a coefficient of the total of the family** (Core `def:reference-coefficient`, `prop:polarisation`), with the reference length in the units of `a₀`: for a block size `M ≥ δ₆⁻¹` the number `K₉` depends on `M`, the numbers of the
reference coefficients, and the radii. -/
theorem StepFrame.IsCoefficient.isRefCoeff (hsimple : G.IsSimple) {P₀ : DerivedConstants Φ.Pd.setting.hG C.L} (hP₀ : P₀.Good) (hP : Φ.Pd.setting.consts.SameNumbers P₀) (hβd : Φ.Pd.βd ≤ P₀.βb) (hL : 28 ≤ C.L)
    (hK : Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG) (hδ : (C.M : ℝ)⁻¹ ≤ Φ.ref.δ₆) {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ β : ℝ} {j : ℕ} {hj : j + 1 ≤ C.k} (hE₀ : 0 < E₀)
    (hα₀ : 0 < Φ.c.ᾱ₀) (hα₁ : 0 < Φ.c.ᾱ₁) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ Φ.c.κ)
    (hE : (E (j + 1) hj).IsRegular G (fun X ↦ pairSpace Φ.Pd (j + 1) ((C.pi (j + 1) hj).unionSites X) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) E₀ Φ.c.κ) (hcov : Φ.c.IsCovariantFamily hj (E (j + 1) hj)) (hc : Φ.IsCoefficient E E₀ β (j + 1) hj) :
    Φ.c.IsRefCoeff (N * (Φ.ref.Cs * (C.M : ℝ) ^ 6 * Cover.polC9 Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.c.ᾱ₀ Φ.c.ᾱ₁ 1 C.M)) ((C.L : ℝ) ^ C.k * Φ.ℓr) hj (E (j + 1) hj) E₀ β := by
  have : NeZero Φ.c.minimiser.R₂ := ⟨Φ.c.minimiser.R₂_pos.ne'⟩
  obtain ⟨T, hT, ch, -, hc⟩ := hc
  -- the chart over the sequence of the torus
  obtain ⟨c, hc'⟩ : ∃ c : ZoneChart C.seqDom Φ.Pd.setting.pair univ (j + 1) hj, polPhi C.seqDom c (E (j + 1) hj).toTermFamily = polPhi Φ.D₀.toSeqDom ch T.E := by
    refine ⟨ZoneChart.changeDomains (S := Φ.D₀.toSeqDom) (Q := Φ.Q₀) (Ω' := C.pairSeq.toSeqDom.Ω) (h0 := C.pairSeq.toSeqDom.Ω_zero) (h1 := C.pairSeq.toSeqDom.Ω_succ) (h2 := C.pairSeq.toSeqDom.Ω_top) (h3 := C.pairSeq.toSeqDom.cubes)
      (h4 := C.pairSeq.toSeqDom.sep) (hR' := C.pairSeq.toSeqDom.one_le_R) ch, funext fun B => ?_⟩
    rw [hT]
    exact Finset.sum_congr rfl fun y _ => finsum_congr fun X => finsum_congr fun _ => toTermFamily_levelPoint Φ.D₀ E hj X _ y
  obtain ⟨a, c₀, C₀, -, -, -, hnear⟩ := exists_hasNearBounds_toTermFamily Φ.Pd.setting.hG C.seqDom P₀ hP₀
  have han := (hnear Φ.Pd rfl hP hL hβd hj c (E (j + 1) hj) hα₀ hα₁ hE).analyticAt_polPhi
  have hR : 27 ≤ Φ.c.minimiser.R₂ := by
    have h1 := Φ.c.minimiser.twentyOne_mul_le_R₂
    have h2 := Φ.c.minimiser.one_lt_L
    omega
  have hLe : C.L ≤ C.L ^ Φ.c.eMc := by
    refine le_trans ?_ Φ.c.L_mul_R₂_add_one_mul_M₁_le
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) Φ.c.minimiser.M₁_pos)
  have hF := hE.eventually_torusTotal_eq_polPhi hK (Φ.c.fits_torus hj) hR hLe hP₀ hP hL hα₀ hα₁ c
  have hsymm := fun h : LatticeSymm (C.cellNum (j + 1)) => hE.eventually_polPhi_fieldEquiv hK (Φ.c.fits_torus hj) hR hLe hP₀ hP hL hα₀ hα₁ c (hcov h)
  -- the polarisation
  obtain ⟨a₆, C₂₀, δ, Ct, -, -, -, -, hpol⟩ := _root_.CoreLean.Cover.prop_polarisation_property G Φ.Pd.setting.hG G.isClosed_mats G.isConnected_carrier C.seqDom P₀ hP₀ (hsimple.simpleLie Φ.Pd.setting.hG)
  obtain ⟨P, hPT, -⟩ := hpol Φ.D₀.toSeqDom Φ.Q₀ rfl hP Φ.Pd.setting.layer_ϱb.ge (Φ.Pd.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) (hβd.trans_eq hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm) (Nat.succ_pos j) hj ch hα₀ hα₁ hE₀ hκ T
  have hb := hc P hPT
  have hPc : ∀ B₁ B₂ : LBond (zoneT C.seqDom Φ.Pd.setting.pair univ (j + 1) hj) → G.lieCSubmodule Φ.Pd.setting.hG,
      polForm C.seqDom c (E (j + 1) hj).toTermFamily B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)) := fun B₁ B₂ =>
    (congrArg (fun F => iteratedFDeriv ℂ 2 F 0 ![B₁, B₂]) hc').trans (hPT B₁ B₂)
  have h1 : Φ.c.familyCoeff hj (E (j + 1) hj) = N * Cover.polBeta C.seqDom Φ.Pd.setting.pair hj P := by
    have h2 := polBeta_eq_sum_polK_zero_one (hsimple.simpleLie Φ.Pd.setting.hG) (C.pairSeq.cellNum_eq_nn hj).symm han hPc hsymm
    exact (polarisationBeta_eq_mul hsimple (C.pairSeq.cellNum_eq_nn hj).symm han.contDiffAt hF hPc).trans (congrArg (fun z : ℂ => (N : ℂ) * z) h2.symm)
  -- the bound
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hM : ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM) = C.M := by
    show (C.L : ℝ) ^ C.eM = ((C.L ^ C.eM : ℕ) : ℝ)
    exact (Nat.cast_pow _ _).symm
  rw [hM, min_eq_right hδ] at hb
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hM0 : (0 : ℝ) < C.M := by exact_mod_cast pow_pos C.L_pos _
  have hexp : -((C.M : ℝ)⁻¹ / 4) * (Φ.ℓr / (4 * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k (j + 1))) = -((C.L : ℝ) ^ C.k * Φ.ℓr / (16 * C.M * C.L ^ (j + 1))) := by
    have h2 : sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k (j + 1) = (C.L : ℝ) ^ (j + 1) / C.L ^ C.k := by
      rw [Φ.D₀.sp_toSeqDom, Scales.spacing, zpow_sub₀ hL0.ne', zpow_natCast, zpow_natCast]
    rw [h2]
    field_simp
    ring
  have h3 : ((β : ℝ) : ℂ) - Φ.c.familyCoeff hj (E (j + 1) hj) = N * (((β / N : ℝ) : ℂ) - Cover.polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P) := by
    rw [h1, mul_sub, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N))]
    rfl
  rw [DensityConstants.IsRefCoeff, h3, norm_mul, Complex.norm_natCast, CubeSystem.refBound]
  refine (mul_le_mul_of_nonneg_left hb hN.le).trans_eq ?_
  have h4 : ∀ a₆ C₂₀ δ Ct α₀ α₁ M : ℝ, Cover.polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ M = Cover.polC9 a₆ C₂₀ δ Ct α₀ α₁ 1 M * E₀ := fun _ _ _ _ _ _ _ => by simp only [Cover.polC9, mul_one, mul_assoc]
  rw [hexp, h4]
  ring

/-- **A covariant family of a frame has a covariant total** (Core `def:regular-terms`(iv)): for a block size beyond a threshold. -/
theorem StepFrame.exists_isCovariantFamily {L : ℕ} (hL : 28 ≤ L) {h : ℕ} (hLh : L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ m₀ : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ →
      ∀ C : CubeSystem, C.L = L → m₀ ≤ C.eM → ∀ Φ : StepFrame C G, Φ.Pd.setting.consts.SameNumbers P₀ → Φ.Pd.βd ≤ P₀.βb → Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG → 0 < Φ.c.ᾱ₀ → 0 < Φ.c.ᾱ₁ →
      ∀ {j : ℕ} {hj : j + 1 ≤ C.k} {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {E₀ κ : ℝ}, E.IsRegular G (fun X ↦ pairSpace Φ.Pd (j + 1) ((C.pi (j + 1) hj).unionSites X) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) E₀ κ →
        E.SumCovariant Φ.c.hG hj Φ.c.a₀v (fun X ↦ pairSpace Φ.Pd (j + 1) ((C.pi (j + 1) hj).unionSites X) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) → Φ.c.IsCovariantFamily hj E := by
  obtain ⟨m₀, H⟩ := exists_mem_pairSpace_of_minimalField (G := G) hL hLh hh
  refine ⟨m₀, fun {P₀} hP₀ hpg C hCL hCe Φ hP hβd hK hα₀ hα₁ j hj E E₀ κ hE hcov h => ?_⟩
  subst hCL
  have : NeZero Φ.c.minimiser.R₂ := ⟨Φ.c.minimiser.R₂_pos.ne'⟩
  obtain ⟨τ, hτ, hmem⟩ := H hP₀ hpg C.eM hCe Φ.Pd.Br hα₀ hα₁
  have hR : 27 ≤ Φ.c.minimiser.R₂ := by
    have h1 := Φ.c.minimiser.twentyOne_mul_le_R₂
    have h2 := Φ.c.minimiser.one_lt_L
    omega
  have hLe : C.L ≤ C.L ^ Φ.c.eMc := by
    refine le_trans ?_ Φ.c.L_mul_R₂_add_one_mul_M₁_le
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) Φ.c.minimiser.M₁_pos)
  exact hcov.eventually_torusTotal_fieldEquiv (P := Φ.Pd) Φ.c.minimiser.a₀v_pos hE hK (Φ.c.fits_torus hj) hR hLe hP₀ hP hβd hL hτ (fun hU X => hmem C rfl rfl Φ.Pd hP rfl hj hU X) h

end CoreLean.WilsonLoop

end

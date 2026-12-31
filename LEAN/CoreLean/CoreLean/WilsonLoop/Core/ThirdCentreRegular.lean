module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Core.StrictRoot
public import CoreLean.WilsonLoop.Core.SupportRestriction
public import CoreLean.WilsonLoop.Lattice.GFieldConfig

/-!
# Regularity at a real centre of the third link

Core `thm:minimiser`(i), `lem:third-gauge-regular` and
`prop:membership-chain`(c). On the support one may use the bounds of the
real minimiser directly. A plaquette or bond starting in a domain need
not be contained in it. Its other sites lie at most one layer lower.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField
  RetainedVariational PairConcrete LatticePaths RetainedGauge Transports GridMaps
  PairTerms LatticeKappa SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {C : CubeSystem} {e R R₀ : ℕ} {he : e ≤ C.mT} [NeZero R] [NeZero R₀]
  {D : DomainSeq C.toScales e he R} {T X : Finset (Site C.size)}
  {j : ℕ} {τ : ℕ → ℝ} {U : GField G C.size}

omit [NeZero R] [NeZero N] in
/-- The part of `lem:third-gauge-regular` on a reading set. Only the
intersection of each domain with this set has to lie in the domain of the
minimiser. The estimate of the current uses the two ends of the bond. -/
theorem thirdCentreRegularIn (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀)
    {α : ℝ} (hα : 0 ≤ α) (hRM : 1 ≤ R * C.L ^ e)
    (hU : restrict T U ∈ regularFields D T hG α) {Ω : ℕ → Finset (Site C.size)}
    (hj : j ≤ C.k) (hX : X ⊆ T) (hΩ : ∀ i ≤ j, X ∩ Ω i ⊆ D.Ω i)
    (hsmall : ∀ i ≤ j, (C.L : ℝ) ^ 3 * α ≤ τ i) :
    IsRegularIn hG D₀.toSeqDom τ j (fun i ↦ C.toTorus (Ω i)) (C.toTorus X)
      (U.toConfig.cast D₀.size_eq_N0) := by
  have hL : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
  have hR : 1 ≤ D.toDomSeq.RM := by rw [D.toDomSeq_RM]; exact_mod_cast hRM
  have hnear {i : ℕ} (hi : i ≤ j) {x y : Site C.size} (hx : x ∈ X) (hx' : x ∈ Ω i)
      (hd : dinf y x ≤ 3) : y ∈ D.Ω (i - 1) :=
    (D.toDomSeq.mem_iff y _).2 (Nat.sub_le_iff_le_add.2
      (((D.toDomSeq.mem_iff x i).1 (hΩ i hi (Finset.mem_inter.2 ⟨hx, hx'⟩))).trans
        (D.toDomSeq.near hR hd)))
  have hsp (i : ℕ) : C.spacing i ≤ C.L * C.spacing (i - 1) := by
    rw [← C.spacing_succ]
    exact C.spacing_monotone (by omega)
  have hT := D₀.ef_preimage_toTorus X
  constructor
  · intro i hi μ ν x _ hx hp
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    have hp' := (plaqIn_fineSet_cast_iff hT).1 hp
    have hcorn : plaqCorners x μ ν ⊆ T ∩ D.Ω (i - 1) := fun y hy ↦
      Finset.mem_inter.2 ⟨hX (hp' hy), hnear hi (plaqCorners_subset_iff.1 hp').1
        (D₀.ef_cast_mem_toTorus_iff.1 hx) ((dinf_le_two_of_mem_plaqCorners hy).trans (by decide))⟩
    have h := plaqDev_extend_le_of_mem_regularFields D hG hα hU U
      ((Nat.sub_le i 1).trans (hi.trans hj)) hcorn
    rw [extend_restrict, coe_plaqDev] at h
    rw [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom]
    have hdiv : C.spacing 0 / C.spacing (i - 1) ≤
        C.L * (C.spacing 0 / C.spacing i) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (C.spacing_pos _) (C.spacing_pos _),
        mul_comm (C.L : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsp i) (C.spacing_pos _).le
    refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le) hdiv 2) hα).trans ?_)
    rw [mul_pow, ← mul_assoc, mul_comm α]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL (by decide : 2 ≤ 3)) hα).trans (hsmall i hi)) (sq_nonneg _)
  · intro i hi μ x hx hb
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    have hb' := (isInteriorBond_fineSet_cast_iff hT).1 hb
    have h₁ {y : Site C.size} (hy : dinf y x ≤ 3) := hnear hi (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb')).1
      (D₀.ef_cast_mem_toTorus_iff.1 hx) hy
    have h := ((restrict_mem_regularFields_iff U).1 hU).2 (i - 1)
      ((Nat.sub_le i 1).trans (hi.trans hj)) (μ,x) (innerBondsIn_mono hX hb')
      (mem_bondsIn.2 ⟨h₁ (by simp), h₁ ((dinf_add_unit x μ).trans (by decide))⟩)
    rw [D₀.sp_toSeqDom, D₀.aC_toSeqDom, current_cast]
    have ha := C.spacing_pos (i - 1)
    refine (mul_le_mul (pow_le_pow_left₀ (C.spacing_pos i).le (hsp i) 3) h
      (norm_nonneg _) (by positivity)).trans (le_trans (le_of_eq ?_) (hsmall i hi))
    rw [mul_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 3 ha.ne')]

/-- The centre of `def:chain-pair` satisfies the regularity condition in
every smaller sequence covered by the support and the domains of the link.
The loss of three powers of `L` is needed only at the boundary of a layer. -/
theorem thirdCentreRegular [CompactSpace G.carrier]
    (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀)
    {r : ℝ} {hr : G.IsLogRadius r} {a₀v a₁v B₃ ε : ℝ} {Kd : BackgroundFieldNumbers}
    {V : Data G C.toScales} {Z : MinimiserCentre G C.toScales}
    (hmin : D.MinimiserHyp hr T hG a₀v a₁v B₃)
    (hcentre : D.IsCentreAt hr hG T a₀v a₁v Kd ε V Z)
    (hV : IsRegularData hr D T V ε) (hε : 0 ≤ ε) (hε' : ε ≤ a₁v) (hB : 0 ≤ B₃)
    {Ω : ℕ → Finset (Site C.size)} (hj : j ≤ C.k) (hX : X ⊆ T)
    (hΩ : ∀ i ≤ j, Ω i ⊆ D.Ω i)
    (hsmall : ∀ i ≤ j, (C.L : ℝ) ^ 3 * (B₃ * ε) ≤ τ i) :
    IsLayerRegular hG D₀.toSeqDom 1 τ
      (selfRoot hG D₀.toSeqDom j (fun i ↦ C.toTorus (Ω i)) (C.toTorus X)
        (Z.field.toConfig.cast D₀.size_eq_N0)).P := by
  have hreg : restrict T Z.field ∈ regularFields D T hG (B₃ * ε) := by
    rw [hcentre.restrict_field]
    exact hmin.toMinimiserUniquenessHyp.axialMinimiser_mem_regularFields _ hε hε' hV
  have hα := mul_nonneg hB hε
  have hL := C.three_le_L
  have ht (i) (hi : i ≤ j) : B₃ * ε ≤ τ i :=
    (le_mul_of_one_le_left hα (one_le_pow₀ (Nat.one_le_cast.2 C.L_pos))).trans (hsmall i hi)
  have hw {i : ℕ} (hi : i ≤ j) (h1 : 1 ≤ i) {x : Site C.size} (hx : x ∈ Ω i) :
      x ∈ D.Ω 1 := D.Ω_anti h1 (hΩ i hi hx)
  have hrm : 1 ≤ R * C.L ^ e := by have := hmin.four_mul_L_le; omega
  have hin := thirdCentreRegularIn D₀ hα hrm hreg hj hX
    (fun i hi ↦ Finset.inter_subset_right.trans (hΩ i hi)) hsmall
  refine ⟨le_rfl, (isGField_cast _).2 Z.field.isGField_toConfig, ?_, ?_, hin.plaq,
    fun i hi μ x hx hb ↦ (hin.current i hi μ x hx hb).trans_eq (one_mul _).symm⟩
  · intro i hi h1 μ ν x hp
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    have hp' := (plaqIn_fineSet_cast_iff (D₀.ef_preimage_toTorus (Ω i))).1 hp
    have hsub : Ω i ⊆ T ∩ D.Ω i := fun _ hx ↦ Finset.mem_inter.2
      ⟨hmin.hasCollar.Ω_one_subset (hw hi h1 hx), hΩ i hi hx⟩
    have h := plaqDev_extend_le_of_mem_regularFields D hG hα hreg Z.field (hi.trans hj)
      (hp'.trans hsub)
    rw [extend_restrict, coe_plaqDev] at h
    change CoreLean.hs ((plaq (Z.field.toConfig.cast D₀.size_eq_N0) μ ν (x.cast D₀.size_eq_N0) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
    rw [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom]
    exact h.trans (mul_le_mul_of_nonneg_right (ht i hi) (sq_nonneg _))
  · intro i hi h1 μ x hb
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    have hb' := mem_bondsIn.1 ((cast_mem_bondsOf_fineSet_iff (D₀.ef_preimage_toTorus (Ω i))).1 hb)
    have hc {y : Site C.size} (hy : dinf y x ≤ 3) : y ∈ T :=
      hmin.hasCollar _ _ (hw hi h1 hb'.1) (hy.trans (by omega))
    have hbT : (μ,x) ∈ innerBondsIn T := by
      refine mem_innerBondsIn.2 fun ν _ ↦ ⟨fun _ hy ↦ hc ?_, fun y hy ↦ hc ?_⟩
      · exact (dinf_le_two_of_mem_plaqCorners hy).trans (by decide)
      · exact (dinf_triangle y (x - unit _ ν) x).trans
          (Nat.add_le_add (dinf_le_two_of_mem_plaqCorners hy) (dinf_sub_unit x ν))
    have h := ((restrict_mem_regularFields_iff Z.field).1 hreg).2 i (hi.trans hj) (μ,x)
      hbT (mem_bondsIn.2 ⟨hΩ i hi hb'.1, hΩ i hi hb'.2⟩)
    change ‖current (aC D₀.toSeqDom) hG (Z.field.toConfig.cast D₀.size_eq_N0) μ
      (x.cast D₀.size_eq_N0)‖ ≤ _
    rw [D₀.aC_toSeqDom, current_cast, D₀.sp_toSeqDom]
    exact h.trans (div_le_div_of_nonneg_right ((ht i hi).trans_eq (one_mul _).symm) (pow_pos (C.spacing_pos i) 3).le)

omit [NeZero N] in
/-- Over itself the real gauge field can use the factor `1/256` in
`prop:membership-chain`(c). The current is the third form of (E4). -/
theorem thirdCentreExplicit {S : SeqDom} {ρ : StepRadii} {β : ℝ}
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {Y : Set (Tor (ellT S.L S.mT))}
    {V : Config N (SequenceAverages.N0 S)} (hc : G.carrier ≤ G.complexified)
    (hv : ρ.IsValid N S.L) (hreg : ∀ i ≤ j, 16 * ρ.CJ * ρ.reg i ≤ ρ.ρ₀ i)
    (hV : IsGField G V) (hr : IsRegularIn hG S (fun i ↦ ρ.reg i / 16) j Ω Y V) :
    ExplicitConditions S G β Ω j Y (fun _ ↦ 1 / 256) ρ.ρ₀ ρ.ρ₁ ρ.CJ V
      (current (aC S) hG V) V 0 0 0 (current (aC S) hG V) := by
  have hJ := zero_lt_one.trans_le hv.one_le_CJ
  have h₀ (i) : 0 ≤ 1 / 256 * (ρ.ρ₀ i / ρ.CJ) :=
    mul_nonneg (by norm_num) (div_nonneg (hv.ρ₀_nonneg i) hJ.le)
  have h₁ (i) : 0 ≤ 1 / 256 * ρ.ρ₁ i := mul_nonneg (by norm_num) (hv.ρ₁_nonneg i)
  have h₂ (i) (hi : i ≤ j) : ρ.reg i / 16 ≤ 1 / 256 * (ρ.ρ₀ i / ρ.CJ) := by
    rw [← mul_div_assoc, le_div_iff₀ hJ]
    linarith only [hreg i hi]
  have hp (i x) (hx : InLayer S Ω j i x) (μ ν) (hn : μ ≠ ν)
      (h : PlaqIn (fineSet S Y) μ ν x) :
      CoreLean.hs ((plaq V μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        1 / 256 * ρ.ρ₀ i * (a0 S / sp S.L S.k i) ^ 2 :=
    (hr.plaq i hx.le μ ν x hn hx.mem h).trans
      (mul_le_mul_of_nonneg_right ((h₂ i hx.le).trans (mul_le_mul_of_nonneg_left
        (div_le_self (hv.ρ₀_nonneg i) hv.one_le_CJ) (by norm_num))) (sq_nonneg _))
  have hz := G.lie_subset_lieC G.zero_mem_lie
  refine ⟨fun _ _ _ ↦ by simp [expU_zero], hV, fun μ x ↦ hc (hV μ x),
    fun _ _ _ ↦ hz, hp, hp, ?_, ?_, fun _ _ _ _ _ ↦ hz, fun _ _ ↦ hz,
    fun μ x _ ↦ G.lie_subset_lieC (current_mem_lie hG (a0 S) hV μ x),
    fun _ _ _ _ _ ↦ neg_zero.symm, ?_, ?_, ?_, ?_, ?_,
    fun i x hx μ hi ↦ (hr.current i hx.le μ x hx.mem hi).trans (h₂ i hx.le)⟩
  · intro i _ _ _ _
    simpa using h₁ i
  · intro i _ _ _ _ _
    simpa [gradU, Dfw, Ad] using h₁ i
  · intro μ x _
    simp [Ds2, D0, Dbw, Dfw, Ad]
  · intro i _ _ _ _ _ _
    simpa using h₀ i
  · intro i _ _ _ _ _ _ _ _ _ _ _
    simpa [Ad] using h₀ i
  · intro i _ _ _
    simpa using h₀ i
  · intro i _ _ _ _ _ _ _ _
    simpa [Ad] using h₀ i

/-- The field regularity required by `StepFrame.isReadPair_of_family` and
the explicit conditions on the same domain at the real centre. This uses
the small-data bound throughout the covered domains. -/
theorem thirdCentreRead [CompactSpace G.carrier]
    (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀)
    {r : ℝ} {hr : G.IsLogRadius r} {a₀v a₁v B₃ ε β : ℝ} {Kd : BackgroundFieldNumbers}
    {V : Data G C.toScales} {Z : MinimiserCentre G C.toScales}
    (hmin : D.MinimiserHyp hr T hG a₀v a₁v B₃)
    (hcentre : D.IsCentreAt hr hG T a₀v a₁v Kd ε V Z)
    (hV : IsRegularData hr D T V ε) (hε : 0 ≤ ε) (hε' : ε ≤ a₁v) (hB : 0 ≤ B₃)
    {Ω : ℕ → Finset (Site C.size)} (hj : j ≤ C.k) (hX : X ⊆ T)
    (hΩ : ∀ i ≤ j, Ω i ⊆ D.Ω i)
    (hc : G.carrier ≤ G.complexified) {ρ : StepRadii} (hv : ρ.IsValid N C.L)
    (hreg : ∀ i ≤ j, 16 * ρ.CJ * ρ.reg i ≤ ρ.ρ₀ i)
    (hsmall : ∀ i ≤ j, (C.L : ℝ) ^ 3 * (B₃ * ε) ≤ ρ.reg i / 16) (s : PairSize) :
    let U₁ := Z.field.toConfig.cast D₀.size_eq_N0
    let Λ := fun i ↦ C.toTorus (Ω i)
    IsLayerRegular hG D₀.toSeqDom ρ.Kreg (fun i ↦ ρ.factor s j i * ρ.reg i)
      (selfRoot hG D₀.toSeqDom j Λ (C.toTorus X) U₁).P ∧
    ExplicitConditions D₀.toSeqDom G β Λ j (C.toTorus X) (fun _ ↦ 1 / 256) ρ.ρ₀ ρ.ρ₁ ρ.CJ
      U₁ (current (aC D₀.toSeqDom) hG U₁) U₁ 0 0 0 (current (aC D₀.toSeqDom) hG U₁) := by
  have h := thirdCentreRegular (τ := fun i ↦ ρ.reg i / 16) D₀ hmin hcentre hV
    hε hε' hB hj hX hΩ hsmall
  have hn (i : ℕ) : 0 ≤ ρ.reg i / 16 := div_nonneg (hv.reg_nonneg i) (by norm_num)
  refine ⟨(h.mono_const hv.one_le_Kreg fun i _ ↦ hn i).mono ?_,
    thirdCentreExplicit hc hv hreg h.real (h.regularIn (fun i _ ↦ hn i) fun i _ ↦ (one_mul _).le)⟩
  intro i hi
  rw [div_eq_inv_mul]
  simpa only [one_div] using mul_le_mul_of_nonneg_right
    (hv.factor_mem (S := D₀.toSeqDom) s (j := j) (l := i) hi).1 (hv.reg_nonneg i)

/-- Combine the two regions of `lem:third-gauge-regular`. For the global
clauses of `IsLayerRegular` the cover is needed also at sites of the
positive domains away from the reading set. The neighbourhood of radius
one contains every plaquette meeting a site. On the outer region the plaquettes have the numbers of the
class, and the currents these numbers times the constant `Kreg`. -/
theorem thirdCentreCover (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀)
    {I O : Finset (Site C.size)} {Ω : ℕ → Finset (Site C.size)}
    {V : Config N (SequenceAverages.N0 D₀.toSeqDom)} {ρ : StepRadii} {s : PairSize}
    (hv : ρ.IsValid N C.L) (hV : IsGField G V)
    (hi : IsRegularIn hG D₀.toSeqDom (fun i ↦ ρ.reg i / 16) j (fun i ↦ C.toTorus (Ω i))
      (C.toTorus I) V)
    (hop : ∀ i ≤ j, ∀ μ ν x, μ ≠ ν → D₀.toSeqDom.ef x ∈ C.toTorus (Ω i) →
      PlaqIn (RetainedSmallField.fineSet D₀.toSeqDom (C.toTorus O)) μ ν x →
      CoreLean.hs ((plaq V μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        ρ.factor s j i * ρ.reg i * (a0 D₀.toSeqDom / sp D₀.toSeqDom.L D₀.toSeqDom.k i) ^ 2)
    (ho : IsRegularIn hG D₀.toSeqDom (fun i ↦ ρ.Kreg * (ρ.factor s j i * ρ.reg i)) j
      (fun i ↦ C.toTorus (Ω i)) (C.toTorus O) V)
    (hcover : ∀ i ≤ j, ∀ x ∈ Ω i, x ∈ X ∨ 1 ≤ i →
      siteNbhd {x} 1 ⊆ I ∨ siteNbhd {x} 1 ⊆ O) :
    IsLayerRegular hG D₀.toSeqDom ρ.Kreg (fun i ↦ ρ.factor s j i * ρ.reg i)
      (selfRoot hG D₀.toSeqDom j (fun i ↦ C.toTorus (Ω i)) (C.toTorus X) V).P := by
  let α := fun i ↦ ρ.factor s j i * ρ.reg i
  have hle (i) (hil : i ≤ j) : ρ.reg i / 16 ≤ α i := by
    rw [div_eq_inv_mul]
    simpa only [one_div] using mul_le_mul_of_nonneg_right
      (hv.factor_mem (S := D₀.toSeqDom) s hil).1 (hv.reg_nonneg i)
  have hα0 (i) (hil : i ≤ j) : 0 ≤ α i :=
    (div_nonneg (hv.reg_nonneg i) (by norm_num)).trans (hle i hil)
  have hI : IsRegularIn hG D₀.toSeqDom α j (fun i ↦ C.toTorus (Ω i)) (C.toTorus I) V :=
    hi.mono_numbers hle
  have hp (i) (hil : i ≤ j) (μ ν) (x : Site C.size) (hx : D₀.toSeqDom.ef
      (x.cast D₀.size_eq_N0) ∈ C.toTorus (Ω i)) (hx' : x ∈ X ∨ 1 ≤ i) :
      CoreLean.hs ((plaq V μ ν (x.cast D₀.size_eq_N0) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α i * (a0 D₀.toSeqDom / sp D₀.toSeqDom.L D₀.toSeqDom.k i) ^ 2 := by
    by_cases hne : μ = ν
    · subst ν
      rw [LatticePaths.plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
      exact mul_nonneg (hα0 i hil) (sq_nonneg _)
    have hP : PlaqIn (RetainedSmallField.fineSet D₀.toSeqDom (C.toTorus (siteNbhd {x} 1))) μ ν
        (x.cast D₀.size_eq_N0) := (plaqIn_fineSet_cast_iff (D₀.ef_preimage_toTorus _)).2
      (plaqCorners_subset_siteNbhd hne (Finset.mem_singleton_self x) (mem_plaqCorners_self _ _ _))
    rcases hcover i hil x (D₀.ef_cast_mem_toTorus_iff.1 hx) hx' with h | h
    · exact hI.plaq i hil μ ν _ hne hx
        (RetainedSmallField.plaqIn_mono D₀.toSeqDom (Set.preimage_mono (C.toScales.toTorus_mono h)) hP)
    · exact hop i hil μ ν _ hne hx
        (RetainedSmallField.plaqIn_mono D₀.toSeqDom (Set.preimage_mono (C.toScales.toTorus_mono h)) hP)
  have hJ (i) (hil : i ≤ j) (μ) (x : Site C.size) (hx : D₀.toSeqDom.ef
      (x.cast D₀.size_eq_N0) ∈ C.toTorus (Ω i)) (hx' : x ∈ X ∨ 1 ≤ i) :
      sp D₀.toSeqDom.L D₀.toSeqDom.k i ^ 3 *
        ‖current (aC D₀.toSeqDom) hG V μ (x.cast D₀.size_eq_N0)‖ ≤ ρ.Kreg * α i := by
    have hb : IsInteriorBond D₀.toSeqDom (RetainedSmallField.fineSet D₀.toSeqDom
        (C.toTorus (siteNbhd {x} 1))) μ (x.cast D₀.size_eq_N0) :=
      (isInteriorBond_fineSet_cast_iff (D₀.ef_preimage_toTorus _)).2
        (mk_mem_innerBondsIn_siteNbhd (Finset.mem_singleton_self x) μ)
    rcases hcover i hil x (D₀.ef_cast_mem_toTorus_iff.1 hx) hx' with h | h
    · exact (hI.current i hil μ _ hx (WalkFamilies.isInteriorBond_mono
        (Set.preimage_mono (C.toScales.toTorus_mono h)) hb)).trans
          (le_mul_of_one_le_left (hα0 i hil) hv.one_le_Kreg)
    · exact ho.current i hil μ _ hx (WalkFamilies.isInteriorBond_mono
        (Set.preimage_mono (C.toScales.toTorus_mono h)) hb)
  refine ⟨hv.one_le_Kreg, hV, ?_, ?_, ?_, ?_⟩
  · intro i hil h1 μ ν x h
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    exact hp i hil μ ν x h.1 (Or.inr h1)
  · intro i hil h1 μ x h
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    exact (le_div_iff₀' (pow_pos (Lattices.sp_pos D₀.toSeqDom.Lpos i) 3)).2
      (hJ i hil μ x h.1 (Or.inr h1))
  · intro i hil μ ν x _ hx h
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    exact hp i hil μ ν x hx (Or.inl (D₀.ef_cast_mem_toTorus_iff.1 h.1))
  · intro i hil μ x hx h
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    exact hJ i hil μ x hx (Or.inl (D₀.ef_cast_mem_toTorus_iff.1 h.1.1))

end CoreLean.WilsonLoop

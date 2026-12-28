module

public import CoreLean.WalkSupport
public import CoreLean.WilsonLoop.Core.StepLink
public import CoreLean.WilsonLoop.Core.SupportedConfigBridge

@[expose] public section

/-!
# Positivity of the Form of the Unit Lattice of a Step on a Support

Core, `thm:unit-lattice`(i), for a step on a support `W` with the operators on the Dirichlet domain `Ω_D` of the step (`def:step-setting`): the form
`⟨CB̃, Δ^{(n)}CB̃⟩` on the functions on a set of bonds of `𝖻^*(𝒪)` with values in `𝔤` is bounded from below by `γ₀Σ_b tr B̃(b)²`. The regularity of the
field is used on `W` only.

* `DomainSeq.isUnitFormSetting_of_support`: a field which is regular on `W ⊇ Ω_n` has the averages of the data near the bonds of the step; for `n = 0` the
  average is the field, and no regularity is needed.
* `DomainSeq.exists_le_unitRealForm_formsOn`: the bound.

## References

* Core, `thm:unit-lattice`(i), `def:step-setting`, `lem:step-term`.
-/

noncomputable section

open scoped Classical Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom GaugeGroup SequenceIndex SequenceAverages MultiscaleAverages RetainedUnit RetainedGauge PairConcrete WalkFamilies

namespace WilsonLoop

/-- The logarithm of an element of `G` near `1` is in `i𝔤`. -/
theorem _root_.CoreLean.GaugeGroup.IsLogRadius.logM_mem_lie {N : ℕ} {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r)
    (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hW : W ∈ G.carrier) (hW1 : ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r) :
    (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := by
  obtain ⟨A, hA, -, -, hlog, -⟩ := hr.chart W hW hW1
  rw [hlog, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  exact hA

namespace DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R] {n : ℕ} {α : ℝ} {W : Finset (Site S.size)}

/-- **The setting of the coordinates at a field which is regular on a support** (Core, `def:step-setting`(iii), `def:coordinate-setting`): the averages
with the logarithm on the ball and with the series agree near the bonds of the step. -/
theorem isUnitFormSetting_of_support (hr : G.IsLogRadius r) (hG : G.LieInput) (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    {F : SupportField G W} (hF : F ∈ regularFields D W hG α) (hW : 1 ≤ n → D.Ω n ⊆ W) (hn : n + 1 ≤ S.k)
    (σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref = averaged D.toSeqDom ((F.extend 1).toConfig.cast D.size_eq_N0) n) :
    σ.IsUnitFormSetting hn r ((F.extend 1).toConfig.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · refine CoordSetting.IsUnitFormSetting.of_r0 hr σ (fun c hcσ ↦ (hcset c).1 hcσ)
      (Finset.ext fun c ↦ (hcset c).trans (D.mem_coarse_cast_stepCoordinateSets hn).symm) (fun c _ b _ => ?_) (fun y _ b _ => ?_) <;>
    · rw [hVref]
      rfl
  · exact D.isUnitFormSetting_of_hasSmallPlaquettes hr hRM hα hc (HasSmallPlaquettes.of_mem_regularFields hG hα hF 1 (Nat.le_of_succ_le hn) (hW h0)) hn σ
      hcset hVref

/-- **`thm:unit-lattice`(i) for a step on a support** (see the module documentation). The numbers depend on `L`, `G`, and `r` only. -/
theorem exists_le_unitRealForm_formsOn [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL3 : 3 ≤ L) (hLo : Odd L) :
    ∃ (Mc m₁ R₁ : ℕ) (γ₀ a₉ : ℝ), 0 < γ₀ ∧ 0 < a₉ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (hn : n + 1 ≤ S.k),
      27 ≤ R → Mc ≤ S.L ^ e → D.Ω (n + 2) = ∅ →
    ∀ {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}, (oldSeq D.toSeqDom n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)),
        C ⊆ Lattices.Lat (ellT D.toSeqDom.L D.toSeqDom.mT) (((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) * sp D.toSeqDom.L D.toSeqDom.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) * sp D.toSeqDom.L D.toSeqDom.k 0) c) →
      (∀ z, (∃ y ∈ D.toSeqDom.Ω (n + 1), dist z y ≤ 3 * sp D.toSeqDom.L D.toSeqDom.k (n + 1)) → z ∈ ΩD) →
    ∀ {mw RW : ℕ} {W : Finset (Site S.size)}, (24 + 5 * R₁) * S.L ^ m₁ ≤ S.L ^ mw →
      IsWalkSupport D.toSeqDom n mw RW ΩD (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) → (1 ≤ n → D.Ω n ⊆ W) →
    ∀ {F : SupportField G W} {α : ℝ}, 0 < α → F ∈ regularFields D W hG α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a₉ →
    ∀ (σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n),
      σ.Vref = averaged D.toSeqDom ((F.extend 1).toConfig.cast D.size_eq_N0) n → (∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) →
      (∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) → σ.IsReal →
    ∀ T ⊆ S.unitStarBonds n hn (D.Ω (n + 1)), ∀ B : T → LieSpace hG,
      γ₀ * fluctPairing T (LieSpace hG) B B ≤ unitRealForm hG
        ((D.stepData r n hn (F.extend 1).toConfig (current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig)).formsOn hG ΩD) T B := by
  have hrM : 0 < avgHoloRadius r (SeqDom.torus L hLo hL3).L := div_pos hr.pos (by
    have : (0 : ℝ) < (SeqDom.torus L hLo hL3).L := by exact_mod_cast (SeqDom.torus L hLo hL3).Lpos
    positivity)
  obtain ⟨M₁, m₁, R₁, ϱ, γ₀, a₉, hγ₀, ha₉, H⟩ := unit_lattice_i_final_support hG G.isClosed_mats G.isConnected_carrier
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) (SeqDom.torus L hLo hL3) hrM
  have hcp := regAvgSmallConst_pos (G := G) hr.pos (show 0 < L by omega)
  refine ⟨max (max M₁ ⌈ϱ⌉₊) L, m₁, R₁, γ₀, min a₉ (regAvgSmallConst G r L), hγ₀, lt_min ha₉ hcp, ?_⟩
  intro S hSL e he R _ D n hn hR hMc hΩ ΩD hwide hcells hnear mw RW W hmw hW hWΩ F α hα hF hMα σ hV hcs hbs hreal T hT B
  subst hSL
  have hM1 : 1 ≤ S.L ^ e := Nat.one_le_pow _ _ S.L_pos
  have hαc : α ≤ regAvgSmallConst G r S.L := (le_mul_of_one_le_left hα.le (by exact_mod_cast hM1)).trans (hMα.trans (min_le_right _ _))
  have hRM : 2 * S.L ≤ R * S.L ^ e := Nat.mul_le_mul (by omega) ((le_max_right _ _).trans hMc)
  have hs := D.isUnitFormSetting_of_support hr hG hRM hα.le hαc hF hWΩ hn σ hcs hV
  have hL := D.isFormLink hcs (fun b hb => (hbs b).2 hb) hG hn hs (current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig) ΩD
  set ee := D.nn_toSeqDom_eq_L_mul_cellNum hn with hee
  set X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n) := ActStep.formOf (S := D.toSeqDom) ee T B with hX
  have hXc : Form1.cast ee X = lieForm hG T B := ActStep.cast_formOf (S := D.toSeqDom) ee B
  have hX0 : ∀ b ∉ bStarO D.toSeqDom n, X b.1 b.2 = 0 := fun b hb => ActStep.formOf_of_notMem (S := D.toSeqDom) ee B fun hb' => hb (by
    rw [← D.bondsOf_unitStarBonds hn]
    exact hT hb')
  have hXl : ∀ μ x, X μ x ∈ G.lie := fun μ x => by
    rw [← Form1.cast_apply_cast ee X, hXc]
    exact lieForm_apply_mem B _ _
  have hBd : WalkLocal.RetainedBaseFieldBounds (S := D.toSeqDom) hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      ((F.extend 1).toConfig.cast D.size_eq_N0) α := by
    have h1 := ((supportedRegularField_toSupported_iff (D := D) hG α _ hα.le).2 hF).2
    rwa [SupportField.supportedConfigValue_toSupported] at h1
  have key := H D.toSeqDom n rfl hn ((le_max_left _ _).trans ((le_max_left _ _).trans hMc))
    ((Nat.le_ceil ϱ).trans (by
      exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans hMc)).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < R))))
    (by change S.toTorus (D.Ω (n + 2)) = ∅; rw [hΩ, Scales.toTorus_empty]) ΩD hwide hcells hnear _ (hW.neighbourhood hmw)
    ((F.extend 1).toConfig.cast D.size_eq_N0) α hα ((LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig _)) ?_ hBd (hMα.trans (min_le_left _ _))
    hr.pos hr.logM_mem_lie ?_ σ hV hcs hbs hreal X hXl
  · rw [unitRealForm_eq, ← hXc]
    change _ ≤ (((D.stepData r n hn (F.extend 1).toConfig (current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig)).formsOn hG ΩD).form _ _).re
    rw [hL.proj X hX0, hL.form _ _ (hL.cmap X hX0) (hL.cmap X hX0), ← two_mul, inv_mul_cancel_left₀ two_ne_zero, unitBil_self,
      D.cast_current_spacing_zero]
    refine le_trans (le_of_eq ?_) key
    rw [fluctPairing_self_eq_sum_hs2_lieForm, ← hXc, Form1.sum_cast_apply]
    refine congrArg (γ₀ * ·) (Finset.sum_filter_of_ne fun b _ hb => ?_).symm
    by_contra hb'
    refine hb ?_
    rw [hX0 b fun h => hb' ⟨(hbs b).2 h.1, fun ⟨c, hc, hcb⟩ => h.2 ⟨c, (hcs c).1 hc, hcb⟩⟩]
    simp [hs2, ntr]
  · rintro μ x' hx'
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
    rw [Config.cast_apply_cast]
    have hb : (μ, x) ∉ bondsIn W := fun h => hx' (by
      rw [mem_bondsIn] at h
      refine ⟨⟨x, h.1, rfl⟩, ?_⟩
      rw [← Site.cast_add_unit]
      exact ⟨_, h.2, rfl⟩)
    show ((F.extend 1 μ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = 1
    rw [SupportField.extend, dite_eq_right hb]
    rfl
  · unfold avgHoloRadius
    rw [show ((SeqDom.torus S.L hLo hL3).L : ℝ) = ((2 * hS D.toSeqDom + 1 : ℕ) : ℝ) from congrArg _ (SequenceAverages.L_eq D.toSeqDom)]

end DomainSeq

end WilsonLoop

end CoreLean

end

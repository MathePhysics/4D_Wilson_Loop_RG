module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData
public import CoreLean.WilsonLoop.Core.RegularRealPoints
public import CoreLean.WilsonLoop.Proof.RegularFamilyGrid

/-!
# The data of the change of base at a real point of a regular family

The proof of Supplement `lem:regular-real-points` applies `lem:change-of-base` at a real parameter
`ϑ ∈ [-2, 2]` of a regular family of scale `j` on `X`, to a set `S` of sites of `T^{(0)}` in `X`,
with `ϱ = α₁/2` and `γ_𝔰 = α₀/2`.  This file restricts the field and the move of the family from
`X⁺` to the set `S⁺` of the sites of `T^{(-1)}` within `6a₀` of `S`, and supplies the hypotheses of
`lem:change-of-base` as `ChangeOfBase.Data`.

## Main statements

* `IsLocalShift.IsRegularFamily.exists_changeOfBase_data`: the data at a real point, from local
  gauges of `U` about the sites of `S`.
* `IsLocalShift.exists_changeOfBase_data_of_isRegularFamily`: the data at a real point under
  `eq:regular-conditions`; the number `r_G` is chosen before the family.

## Implementation notes

* `S` is the finite set `Y` of sites of `T^{(0)}`, read as the first level of the grid of run B.
* The configuration and the move of the data are those of the family on the bonds of `S⁺`; they are
  `1` and `0` elsewhere.  The forms are `(K_ϑ, ψ_ϑ, p_ϑ)` with the diagonal of `K_ϑ` set to `0`,
  and the second entry is `f^B_{𝔰_ϑ}` on the bonds of `S⁺`.
* The exponent is `β_d` or `β_b = (1 + β_d)/2`.

## References

Supplement `lem:regular-real-points`, `eq:regular-conditions`, `lem:change-of-base`,
`def:regular-families`. Core `lem:axial-box`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator Pointwise

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField PairConcrete
  LatticePaths WilsonLoop WilsonLoop.ChangeOfBase

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {A : SeqDom} {s : A.IsLocalShift}
  {X : Set (Tor (ellT A.L A.mT))} {Y : Finset (Site (SequenceAverages.N0 A))}

/-- The sites `Y` of `T^{(0)}`, read as the first level of the grid of run B. -/
local notation "levelOne[" A ", " Y "]" =>
  Finset.image (Site.cast (Eq.symm (nn_succ_succ (hS A) (SeqDom.mT A) (SeqDom.k A) 0))) Y

/-- The set `S⁺` of the sites of `T^{(-1)}` within `6a₀` of the sites `Y` of `T^{(0)}`. -/
local notation "nbhd[" A ", " Y "]" => liftNbhd levelOne[A, Y] (6 * SeqDom.L A)

/-- **`S⁺` lies in `X⁺`** (Supplement `lem:regular-real-points`), for the sites `S = Y` of
`T^{(0)}` in `X`. -/
theorem liftNbhd_subset_fineSet_plusDomain (hY : ∀ y ∈ Y, A.ef y ∈ X) :
    ((nbhd[A, Y] : Finset (Site (SequenceAverages.N0 s.fine))) : Set _) ⊆
      fineSet s.fine (plusDomain A X) :=
  s.siteNbhd_blockCentres Y (6 * A.L) ▸ siteNbhd_blockCentres_subset_fineSet_plusDomain hY

variable [NeZero N] [NeZero (hS A)] [NeZero A.mT] {QA : PairSetting hG A}
  {QB : PairSetting hG s.fine}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)} {j : ℕ}
  {α₀ α₁ αr c : ℝ} {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine}

/-- **The data of the change of base at a real point of a regular family, from local gauges**
(Supplement `lem:regular-real-points`, the application of `lem:change-of-base`): let `ϑ ∈ [-2, 2]`
and let `Y` be a finite set of sites of `T^{(0)}` in `X`.  If `U` is `e^{ia_{-1}B}` in a gauge on
the sites within `6a₀` of each centre of a block of `Y`, with `a_j‖B‖ ≤ c`, and `α₁/2 ≤ c`, the
field `U`, the move `A'_ϑ` and the forms `𝔰_ϑ` near `Y` satisfy the hypotheses of
`lem:change-of-base` with `ϱ = α₁/2` and `γ_𝔰 = α₀/2`, for both exponents `β_d` and
`β_b = (1 + β_d)/2`. -/
theorem IsRegularFamily.exists_changeOfBase_data
    (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F) (hj : 1 ≤ j) (hjk : j ≤ A.k)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hc : α₁ / 2 ≤ c) {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2)
    (hY : ∀ y ∈ Y, A.ef y ∈ X)
    (hgauge : ∀ z ∈ s.blockCentres Y, LocalGauge G U
      (boxR z (fun _ ↦ -(6 * ((2 * hS A + 1 : ℕ) : ℤ))) (fun _ ↦ 6 * ((2 * hS A + 1 : ℕ) : ℤ)))
      (a0 s.fine) (sp s.fine.L s.fine.k (j + 1)) c)
    {β : ℝ} (hβ : β = QB.βd ∨ β = (1 + QB.βd) / 2) :
    ∃ D : ChangeOfBase.Data (h := hS A) (m := A.mT) (k := A.k) G β c,
      D.j = j ∧ D.S = levelOne[A, Y] ∧ D.X = nbhd[A, Y] ∧ D.ρ = α₁ / 2 ∧ D.γ = α₀ / 2 ∧
      D.F = (F t).toSecondEntryForms.offDiag ∧
      HEq D.J (fun b : bondsIn nbhd[A, Y] ↦ (F t).second U b.1.1 b.1.2) ∧
      EqOnBondsIn nbhd[A, Y] D.U U ∧ EqOnBondsIn nbhd[A, Y] D.A (F t).A ∧
      ∀ b : Fin 4 × Site (SequenceAverages.N0 s.fine), b ∉ bondsIn nbhd[A, Y] →
        D.U b.1 b.2 = 1 ∧ D.A b.1 b.2 = 0 := by
  have := neZero_hS s.fine
  have := neZero_mT s.fine
  have hsub := liftNbhd_subset_fineSet_plusDomain (s := s) hY
  have hbond {b : Fin 4 × Site (SequenceAverages.N0 s.fine)} (hb : b ∈ bondsIn nbhd[A, Y]) :
      b.2 ∈ bondsOf (fineSet s.fine (plusDomain A X)) b.1 :=
    ⟨hsub (mem_bondsIn.1 hb).1, hsub (mem_bondsIn.1 hb).2⟩
  have hsp : (ChangeOfBase.grid (hS A) A.mT (A.k + 1)).spacing (j + 1) =
      sp s.fine.L s.fine.k (j + 1) :=
    grid_spacing_seq s.fine (j + 1)
  have hsp₀ : (ChangeOfBase.grid (hS A) A.mT (A.k + 1)).spacing 0 = a0 s.fine :=
    Complex.ofReal_injective (grid_spacing_zero_seq s.fine)
  obtain ⟨hform, hsize⟩ := h.offDiag_on_liftNbhd hα₀ ht hY
  refine exists_data_of_local hj hjk (by positivity) hc (by positivity)
    (fun b hb ↦ h.real_mem b.1 b.2 (hbond hb)) (fun y hy ↦ ⟨fun z hz ↦ ?_, ?_⟩)
    (fun b hb ↦ ⟨(h.real t ht).A b.1 b.2 (hbond hb), ?_⟩) (fun μ ν x hx ↦ ?_) ?_ (hsize β hβ)
  · exact mem_liftNbhd.2 ⟨y, hy, L_eq A ▸ mem_siteBox.1 hz⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [hsp, hsp₀, ← boxR_eq_siteBox, Nat.cast_mul, Nat.cast_ofNat]
    exact hgauge _ (mem_blockCentres.2 ⟨x, hx, rfl⟩)
  · rw [hsp]
    exact h.sp_mul_norm_A_le ht (hbond hb)
  · rw [hsp, hsp₀]
    exact h.sp_sq_mul_norm_gradU_le ht (hx.mono hsub)
  · rw [hsp₀]
    exact hform

/-- **The data of the change of base at a real point of a regular family** (Supplement
`lem:regular-real-points`, the application of `lem:change-of-base` with `ϱ = α₁/2` and
`γ_𝔰 = α₀/2`): there is a number `r_G > 0`, that of Core `lem:axial-box`, such that under
`eq:regular-conditions`, with any numbers `c`, `C_cb`, every regular family of scale `j` on `X`
gives at each `ϑ ∈ [-2, 2]` and each finite set `Y` of sites of `T^{(0)}` in `X` the data of
`lem:change-of-base` with the threshold `c`, for both exponents `β_d` and `β_b = (1 + β_d)/2`.
The field, the move and the second entry are `U`, `A'_ϑ` and `f^B_{𝔰_ϑ}` on the bonds of the set
`S⁺` of the sites of `T^{(-1)}` within `6a₀` of `Y`; the field is `1` and the move is `0` on the
other bonds. -/
theorem exists_changeOfBase_data_of_isRegularFamily (hGc : IsClosed G.mats) :
    ∃ r > (0 : ℝ), ∀ {hG : G.LieInput} {A : SeqDom} [NeZero (hS A)] [NeZero A.mT]
      (s : A.IsLocalShift) {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
      {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
      {j : ℕ} {α₀ α₁ αr c Ccb : ℝ} {X : Set (Tor (ellT A.L A.mT))}
      {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine}
      (Y : Finset (Site (SequenceAverages.N0 A))) (t : ℝ),
      s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F → 1 ≤ j → j ≤ A.k →
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ αr → RegularConditions N A.L r c Ccb α₁ αr →
      t ∈ Set.Icc (-2 : ℝ) 2 → (∀ y ∈ Y, A.ef y ∈ X) →
      ∀ β : ℝ, β = QB.βd ∨ β = (1 + QB.βd) / 2 →
      ∃ D : ChangeOfBase.Data (h := hS A) (m := A.mT) (k := A.k) G β c,
        D.j = j ∧ D.S = levelOne[A, Y] ∧ D.X = nbhd[A, Y] ∧ D.ρ = α₁ / 2 ∧ D.γ = α₀ / 2 ∧
        D.F = (F t).toSecondEntryForms.offDiag ∧
        HEq D.J (fun b : bondsIn nbhd[A, Y] ↦ (F t).second U b.1.1 b.1.2) ∧
        EqOnBondsIn nbhd[A, Y] D.U U ∧ EqOnBondsIn nbhd[A, Y] D.A (F t).A ∧
        ∀ b : Fin 4 × Site (SequenceAverages.N0 s.fine), b ∉ bondsIn nbhd[A, Y] →
          D.U b.1 b.2 = 1 ∧ D.A b.1 b.2 = 0 := by
  obtain ⟨r, hr, H⟩ := exists_localGauge_of_isRegularFamily G hGc
  refine ⟨r, hr, fun {hG A _ _} s {QA QB Lt j α₀ α₁ αr c Ccb X U F} Y t h hj hjk hα₀ hα₁ hαr hR
    ht hY β hβ ↦ ?_⟩
  have hform := hR.form
  refine h.exists_changeOfBase_data hj hjk hα₀ hα₁ (by linarith) ht hY (fun z hz ↦ ?_) hβ
  have hzX : s.fine.ef z ∈ X :=
    Set.image_subset_iff.2 hY (ef_image_blockCentres s Y ▸ Set.mem_image_of_mem _ hz)
  exact (H h hαr hR.axial (by have := A.one_le_mT; omega) z hzX).mono hR.gauge

end CoreLean.Lattices.SeqDom.IsLocalShift

module

public import CoreLean.BlockInverseGamFam

@[expose] public section

/-! # `lem:block-inverse-walks`(i): the local inverse at a given pair

BALABAN_CORE.tex, l. 10333. The composition of `ref_shifted_inverse` (the inverse at the pair `(e^{ia₀𝐁}, 0)` of
`block_extension`) and `transfer_inverse` (conjugation by the gauge transformation `v` of `block_extension`(a)): for a
pair `Φ` admissible for `𝔔_u` on `□̃^{32L}` with `e^{ia₀𝐁} = 𝐔^v` on the bonds of `□̃^{32L}`, the operator
`F_□(Φ) = 1_□(Σ_{ι ∈ I_□}𝒴_ι(Φ) + Σ_{□'}𝒵_{□'})1_□` has an inverse `Γ` on the functions on `S_□` with the entries
`‖Γ[c, c']Z‖ ≤ √N a_c^{-3}a_{c'}(2/γ_b)e^{-θd(c₋, c'₋)}‖Z‖` (`local_inverse_at`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- **The local inverse at a given pair** (`lem:block-inverse-walks`(i)). -/
theorem local_inverse_at (hD : GridDirichlet S hM hR ΩD) {RW : ℕ} (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    {L₀ : ℕ} (P : RetainedPropagatorCorollaryParameters L₀) {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
    (B : Form1 N (SequenceAverages.N0 S)) {α₁ a θc CQ κ γb CT₀ CP CT : ℝ}
    (chart : RetainedDivergenceOperatorChartAt (S := retainedBaseReblock S m hm hC) hG P ΩD 1 B 0 α₁ a θc CQ κ γb
      CT₀ CP CT)
    (hγb : 0 < γb) (hrate : 0 < P.rate) (ccube : ℝ) {CY δY : ℝ} (hCY : 0 ≤ CY) (hδY : 0 < δY)
    {I : Type} {ωY : I → RWalk hD RW} {bY : I → ℝ}
    {KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hY : IsWalkFamily G (dataKind S) (dataKind S) (Qu (hM := hM) (hR := hR) G ccube) CY 2 δY ωY bY KY)
    (hrad : ∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 = 0) (hindep : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ')
    (hadm₀ : Admissible hD RW (Qu (hM := hM) (hR := hR) G ccube) Set.univ
      (Quad.ofPair (AverageHolo.moveC 1 B) 0))
    (hexp₀ : IsWalkExpansion KY (Quad.ofPair (AverageHolo.moveC 1 B) 0)
      (yop S hG (S.ef ⁻¹' ΩD) (AverageHolo.moveC 1 B)))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₀' : θ₀ ≤ δY / 2 / 2) (hθ₀16 : θ₀ ≤ P.rate / 16)
    (hr1 : S.toContSeq.r1 (1 / 2) (P.rate / 8 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr1' : S.toContSeq.r1 (1 / 2) (δY / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : 4 * S.toContSeq.c1 (1 / 2) (δY / 2) * (Real.sqrt N * ((S.L : ℝ) ^ 7 * (countND RW * CY *
      Real.exp (-(11 * δY * (S.L : ℝ) ^ S.mM))))) ≤ γb / 8)
    (Φ : Quad S N) (hΦ : Admissible hD RW (Qu (hM := hM) (hR := hR) G ccube) (enl q (32 * S.L)) Φ)
    (v : Site (SequenceAverages.N0 S) → GLN) (hv : ∀ x, v x ∈ G.carrier) (hvc : ∀ x, v x ∈ G.complexified)
    (hB : ∀ μ x, x ∈ enl q (32 * S.L) → x + unit _ μ ∈ enl q (32 * S.L) →
      AverageHolo.moveC 1 B μ x = Φ.U.gauge v μ x) :
    let T := sBonds (sq0 (ΩD := ΩD) q)
    let F : Dat := (restrBonds T).comp
      (((∑' t : {ι | (ωY ι).X ⊆ enl q (32 * S.L)}, KY t.1 Φ) + zsum hG γb hD).comp (restrBonds T))
    let θ := min θ₀ (min (P.rate / 8 / 2)
      (γb * (P.rate / 8) / (6 * (max κ 1 + γb) * (4 * S.toContSeq.c1 (1 / 2) (P.rate / 8 / 2)))))
    ∃ Γ : Dat, F.comp Γ = restrBonds T ∧ Γ.comp F = restrBonds T ∧ Γ.comp (restrBonds T) = Γ ∧
      (restrBonds T).comp Γ = Γ ∧ ∀ (c c' : LBond S), c ∈ T → c' ∈ T → ∀ Z : Mat, ‖entry Γ c c' Z‖ ≤
        Real.sqrt N * ((c.ac ^ 3)⁻¹ * c'.ac) *
          (2 / γb * Real.exp (-(θ * dB S (layerInitialCenter c) (layerInitialCenter c')))) * ‖Z‖ := by
  intro T F θ
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  obtain ⟨Γ₀, h1, h2, h3, h4, h5⟩ := ref_shifted_inverse hG hD hsep hRM2 hn hWide P hm hC B chart hγb hrate
    (Qu (hM := hM) (hR := hR) G ccube) hCY hδY hY hrad hadm₀ hexp₀ hq hθ₀ hθ₀' hθ₀16 hr1 hr1' hsmall
  obtain ⟨Γ, g1, g2, g3, g4, g5⟩ := transfer_inverse hG hD hRM γb (Qu (hM := hM) (hR := hR) G ccube)
    (fun q r Φ Φ' h => qu_U G ccube q r Φ Φ' h) (fun q r Φ Φ' h => qu_loc G ccube q r Φ Φ' h) hδY.le hY hindep q
    T Φ hΦ v hv hvc B hB hadm₀ Γ₀ h1 h2 h3 h4
  refine ⟨Γ, g1, g2, g3, g4, fun c c' hc hc' Z => ?_⟩
  -- the bound of the entries of `Γ₀`, on all bonds
  let bd : LBond S → LBond S → ℝ := fun c c' =>
    Real.sqrt N * ((c.ac ^ 3)⁻¹ * c'.ac) *
      (2 / γb * Real.exp (-(θ * dB S (layerInitialCenter c) (layerInitialCenter c'))))
  have hbd : ∀ c c' Z, ‖entry Γ₀ c c' Z‖ ≤ bd c c' * ‖Z‖ := by
    intro c c' Z
    have hbd0 : 0 ≤ bd c c' := by
      have := c.ac_pos
      have := c'.ac_pos
      positivity
    by_cases hc : c ∈ T
    · by_cases hc' : c' ∈ T
      · have h := h5 (sElem _ hc) (sElem _ hc') Z
        rwa [sElem_val, sElem_val] at h
      · rw [entry_zero_of_not_mem h3 hc', norm_zero]
        exact mul_nonneg hbd0 (norm_nonneg Z)
    · have e : entry Γ₀ c c' Z = 0 := by
        unfold entry
        exact apply_zero_of_not_mem h4 hc _
      rw [e, norm_zero]
      exact mul_nonneg hbd0 (norm_nonneg Z)
  exact g5 bd hbd c c' Z

end WalkFamilies
end CoreLean

end

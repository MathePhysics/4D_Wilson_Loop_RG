/-
`thm:walks`(iv) of BALABAN_CORE.tex in the Hölder norms, local form, for the terms `𝒟G'_ω` (a difference on the result,
none on the argument): for `y ∈ ptsB` of the first cube and `ζ` supported in `Δ̃(y)`,
`‖ζ𝒟G'_ωλ‖^{(j(y))}_β ≤ b_H(j(y))(C_wM^{-1}c₁)^{|ω|} Σ_{y'} e^{-(7/16)δd_ω(y')}[λ]_{y'}`, with the transports of `𝐔`.

* `walks_Gp_H_D`: from `HDFfac_bound` (the first factor, `units_ii_DF_S` with the uniform constants) and the block
  bounds of the factors `E` (`Efac_bound`) by `walk_bound_phi`.
-/
module

public import CoreLean.WalkHolderW

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices Blocks SmallFieldBlocks SmallFieldDecay SFBounds SFLocal SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
/-- **`thm:walks`(iv), the Hölder norm of `ζ𝒟G'_ωλ` in the local form.** -/
theorem walks_Gp_H_D [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
            (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
            ∀ (b : Bool) (κ : Fin 4) (q₀ : (WalkBridge.toScales S hM hR).Idx)
              (l : List (WalkBridge.toScales S hM hR).Idx)
              (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S), y ∈ ptsB hM hR q₀ → ∀ (Dω : Bp S → ℝ),
              (∀ y' ∈ ptsB hM hR (lastCube q₀ l), IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) l y y' (Dω y')) →
              ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
              (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ≤ (dinf x y.1 : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
              (∀ x x', (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 →
                |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y.1) ^ β) →
              Transports.holderNorm S.L ((S.toDomSeq).sc y.1) U β
                  (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
                    Dd b U κ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l μ) x) ≤
                bHDF S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 Zβ Zi ((S.toDomSeq).sc y.1) *
                  (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM *
                    (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                  ∑ y' ∈ ptsB hM hR (lastCube q₀ l), Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrmB S μ y' := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2
    b κ q₀ l μ y hy Dω hD β hβ0 hβ1 ζ Zβ Zi hZβ hZi hζs hζb hζm
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hδ' : 0 < 7 / 8 * dsf0 S := by positivity
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hKH := SFLocal.KH_ge (1 / 2 : ℝ) (by norm_num)
  have hKD := SFLocal.KD_ge (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hCv : 0 ≤ Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1
    positivity
  have hCg : 0 ≤ Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) := by
    unfold Cg Cd SFBounds.C2 CTh CF SFLocal.Ksf SFLocal.Ksfb Csc Summation.ContSeq.c1
    positivity
  have hb : 0 ≤ Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM := by
    unfold Cw
    positivity
  have hE : ∀ q, FBound (nrmB S) (fun y z => S.dF y.1 z.1) (7 / 8 * dsf0 S)
      (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q) (ptsB hM hR q)
      (fun _ => Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM) := fun q μ y => by
    by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg, -⟩ := data q hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
        fun hy => Efac_bound hM hR hme heM hM3 U hq B u hu H hGp hDl hDg hC10 hC1 hC20 hC2 μ hy⟩
    · exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
        fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩
  have hsm := hsum_inst S hRM
  have hq₀ : (WalkBridge.toDomains S hM hR).InD q₀ := InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)
  obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q₀ hq₀
  have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have hbF : 0 ≤ bHDF S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 Zβ Zi ((S.toDomSeq).sc y.1) := by
    have hF0 := HDFfac_bound hM hR hme heM hM3 U hq₀ B u hu H hGp hbond hC10 hC1 hC20 hC2 b κ 0 hy hβ0 hβ1 ζ hZβ hZi
      hζs hζb hζm
    have hα0 : (0 : ℝ) ≤ α + α₁ := by linarith
    have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
    have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
    have hCd : 0 ≤ Cd S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
      unfold Cd Ksfb CTh CF; positivity
    have hC2' : 0 ≤ SFBounds.C2 S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by unfold SFBounds.C2 Ksf CTh CF; positivity
    have hKs : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S (dsf0 S) (Csc S N) := by unfold CTh CF; positivity
    have hKhb : 0 ≤ Khb S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β := by
      unfold Khb; positivity
    have hal : (0 : ℝ) ≤ 18 * (S.L : ℝ) ^ 2 * (α + α₁) := by positivity
    unfold bHDF QDFu
    positivity
  rw [walkTerm_apply]
  exact walk_bound_phi (nrm := nrmB S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
    (fun v y => nrmB_nonneg v y) (fun y z => ENNReal.toReal_nonneg) hδ'
    (fun v => Transports.holderNorm S.L ((S.toDomSeq).sc y.1) U β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b U κ v x))
    (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U))
    (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) hbF hb q₀ y
    (fun w => HDFfac_bound hM hR hme heM hM3 U hq₀ B u hu H hGp hbond hC10 hC1 hC20 hC2 b κ w hy hβ0 hβ1 ζ hZβ hZi
      hζs hζb hζm) hE hsm l μ Dω hD

end WalkLocal
end CoreLean

end
